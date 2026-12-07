module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ait Sadi Nassima and Chemlal Rezki,
"Dynamical properties of a cellular automaton model of language shift in Algeria",
arXiv:2304.01229 (v2), https://arxiv.org/abs/2304.01229. Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import PaperLib.Dynamics.Complex.Multiplier.Basin
public import Papers.arxiv_2304_01229.Model

/-!
# Rectangular Cylinders and Attracting Basins of Fixed Points

This module formalizes two-dimensional rectangular cylinder sets `[w]_{(i, j)}` on `(ℤ × ℤ) → A`
and the fixed-point attracting-basin results for the cellular automaton `languageShiftCA Pz Pe`
studied by Ait Sadi and Chemlal (`arXiv:2304.01229v2`). Using `Dynamics.attractingBasin` for the
product topology on `(ℤ × ℤ) → Fin 4`, we establish discrete-alphabet convergence criteria,
shift/transpose invariance, threshold/configuration monotonicity, fixed-point cylinder exclusion
for `r ≠ allThreeConfig`, the exterior `0`-barrier for `4 ≤ Pz ∨ 4 ≤ Pe`, single-cell `[3]`
behavior at `(1, 1)` versus `(9, 9)`, domino/tromino `[3]` cylinder inclusions at `(2, 2)` and
`(3, 3)`, and the sharp `Pz ≤ 3 ∧ Pe ≤ 3` classification of cylinder containment.

## Main declarations

* `z2RectSupport`, `z2RectCylinder`, `exists_cylinder_eq_z2RectCylinder`, `isOpen_z2RectCylinder`,
  `isClosed_z2RectCylinder`, `z2RectCylinder_nonempty`, `shift_mem_z2RectCylinder_iff`,
  `transposeZ2Config_mem_z2RectCylinder_iff`: rectangular supports and cylinders.
* `mem_attractingBasin_z2_iff_forall_eventually`, `mem_attractingBasin_z2_iff_z2Box`,
  `mem_attractingBasin_allThreeConfig_iff`, `shift_mem_attractingBasin_allThreeConfig_iff`,
  `transposeZ2Config_mem_attractingBasin_allThreeConfig_iff`,
  `mem_attractingBasin_allThreeConfig_of_le`: discrete-alphabet convergence and
  monotonicity/symmetry of `Dynamics.attractingBasin (languageShiftCA Pz Pe) allThreeConfig`.
* `card_filter_add_mem_z2Box_le_three`,
  `div_two_languageShiftCA_iterate_eq_zero_of_eq_zero_outside_z2Box`,
  `mod_two_languageShiftCA_iterate_eq_zero_of_eq_zero_outside_z2Box`,
  `not_cylinder_subset_attractingBasin_allThreeConfig_of_four_le`,
  `not_z2RectCylinder_subset_attractingBasin_allThreeConfig_of_four_le`,
  `not_z2RectCylinder_subset_attractingBasin_allThreeConfig_of_four_lt`: exterior Moore-box
  intersection bound (`≤ 3`) and cylinder exclusion when `4 ≤ Pz ∨ 4 ≤ Pe`.
* `not_cylinder_subset_attractingBasin_of_ne_allThreeConfig`,
  `not_z2RectCylinder_subset_attractingBasin_of_ne_allThreeConfig`,
  `interior_attractingBasin_eq_empty_of_ne_allThreeConfig`: fixed-point basin cylinder exclusion
  and empty interior for `r ≠ allThreeConfig`.
* `patThree1x1`, `z2RectCylinder_patThree1x1_subset_attractingBasin_one_one`,
  `attractingBasin_languageShiftCA_nine_nine`, `singleThreeZeroConfig`,
  `not_z2RectCylinder_patThree1x1_subset_attractingBasin_nine_nine`: single-cell `[3]` cylinder
  behavior at `(1, 1)` versus `(9, 9)`.
* `patThreeHoriz2`, `patThreeVert2`, `patThreeHoriz3`, `patThreeVert3`,
  `z2RectCylinder_patThreeHoriz2_subset_attractingBasin_two_two`,
  `z2RectCylinder_patThreeVert2_subset_attractingBasin_two_two`,
  `languageShiftCA_three_three_iterate_five_eq_three`,
  `z2RectCylinder_patThreeHoriz3_subset_attractingBasin_three_three`,
  `z2RectCylinder_patThreeVert3_subset_attractingBasin_three_three`,
  `cylinders_subset_attractingBasin_two_two_and_three_three`,
  `exists_cylinder_subset_attractingBasin_allThreeConfig_iff`,
  `forall_not_z2RectCylinder_subset_attractingBasin_allThreeConfig_iff`,
  `nonempty_interior_attractingBasin_allThreeConfig_iff`: domino/tromino `[3]` cylinder
  inclusions at `(2, 2)` and `(3, 3)` and sharp `Pz ≤ 3 ∧ Pe ≤ 3` `iff` classifications.

## Source correspondence

* `arXiv:2304.01229v2`, Section 2 (l. 132–140): `z2RectSupport`, `z2RectCylinder`,
  `exists_cylinder_eq_z2RectCylinder`, `isOpen_z2RectCylinder`, `isClosed_z2RectCylinder`,
  `z2RectCylinder_nonempty`, `shift_mem_z2RectCylinder_iff`,
  `transposeZ2Config_mem_z2RectCylinder_iff`.
* `arXiv:2304.01229v2`, Section 3.2 (l. 614–623): `mem_attractingBasin_z2_iff_forall_eventually`,
  `mem_attractingBasin_z2_iff_z2Box`, `mem_attractingBasin_allThreeConfig_iff`,
  `not_cylinder_subset_attractingBasin_of_ne_allThreeConfig`,
  `not_z2RectCylinder_subset_attractingBasin_of_ne_allThreeConfig`,
  `interior_attractingBasin_eq_empty_of_ne_allThreeConfig`, `patThree1x1`,
  `z2RectCylinder_patThree1x1_subset_attractingBasin_one_one`,
  `attractingBasin_languageShiftCA_nine_nine`, `singleThreeZeroConfig`,
  `not_z2RectCylinder_patThree1x1_subset_attractingBasin_nine_nine`.
* `arXiv:2304.01229v2`, Section 3.2, Proposition 9 (l. 744–781): `patThreeHoriz2`, `patThreeVert2`,
  `patThreeHoriz3`, `patThreeVert3`, `z2RectCylinder_patThreeHoriz2_subset_attractingBasin_two_two`,
  `z2RectCylinder_patThreeVert2_subset_attractingBasin_two_two`,
  `languageShiftCA_three_three_iterate_five_eq_three`,
  `z2RectCylinder_patThreeHoriz3_subset_attractingBasin_three_three`,
  `z2RectCylinder_patThreeVert3_subset_attractingBasin_three_three`,
  `cylinders_subset_attractingBasin_two_two_and_three_three`.
* `arXiv:2304.01229v2`, Section 3.2, Proposition 10 (l. 783–800):
  `card_filter_add_mem_z2Box_le_three`,
  `div_two_languageShiftCA_iterate_eq_zero_of_eq_zero_outside_z2Box`,
  `mod_two_languageShiftCA_iterate_eq_zero_of_eq_zero_outside_z2Box`,
  `not_cylinder_subset_attractingBasin_allThreeConfig_of_four_le`,
  `not_z2RectCylinder_subset_attractingBasin_allThreeConfig_of_four_le`,
  `not_z2RectCylinder_subset_attractingBasin_allThreeConfig_of_four_lt`,
  `exists_cylinder_subset_attractingBasin_allThreeConfig_iff`,
  `forall_not_z2RectCylinder_subset_attractingBasin_allThreeConfig_iff`,
  `nonempty_interior_attractingBasin_allThreeConfig_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01229

open Dynamics SymbolicDynamics.FullShift

/-! ### Two-dimensional rectangular patterns and cylinders -/

/-- Finite `n × m` rectangular lattice support `[pos.1, pos.1 + n) × [pos.2, pos.2 + m)`. -/
def z2RectSupport (pos : ℤ × ℤ) (n m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico pos.1 (pos.1 + n) ×ˢ Finset.Ico pos.2 (pos.2 + m)

/-- Definitional expansion of `z2RectSupport`. -/
theorem z2RectSupport_def (pos : ℤ × ℤ) (n m : ℕ) :
    z2RectSupport pos n m = Finset.Ico pos.1 (pos.1 + n) ×ˢ Finset.Ico pos.2 (pos.2 + m) := rfl

@[simp, grind =]
theorem mem_z2RectSupport_iff {pos : ℤ × ℤ} {n m : ℕ} {p : ℤ × ℤ} :
    p ∈ z2RectSupport pos n m ↔
      (pos.1 ≤ p.1 ∧ p.1 < pos.1 + n) ∧ (pos.2 ≤ p.2 ∧ p.2 < pos.2 + m) := by
  simp [z2RectSupport_def]

/-- Rectangular cylinder set `[w]_{pos}` matching `w : Fin n × Fin m → A` at anchor `pos`. -/
def z2RectCylinder {A : Type*} (pos : ℤ × ℤ) {n m : ℕ} (w : Fin n × Fin m → A) :
    Set ((ℤ × ℤ) → A) :=
  {x | ∀ i : Fin n, ∀ j : Fin m, x (pos.1 + i.1, pos.2 + j.1) = w (i, j)}

/-- Definitional expansion of `z2RectCylinder`. -/
theorem z2RectCylinder_def {A : Type*} (pos : ℤ × ℤ) {n m : ℕ} (w : Fin n × Fin m → A) :
    z2RectCylinder pos w =
      {x | ∀ i : Fin n, ∀ j : Fin m, x (pos.1 + i.1, pos.2 + j.1) = w (i, j)} := rfl

@[simp, grind =]
theorem mem_z2RectCylinder_iff {A : Type*} {pos : ℤ × ℤ} {n m : ℕ} {w : Fin n × Fin m → A}
    {x : (ℤ × ℤ) → A} :
    x ∈ z2RectCylinder pos w ↔
      ∀ i : Fin n, ∀ j : Fin m, x (pos.1 + i.1, pos.2 + j.1) = w (i, j) := Iff.rfl

/-- Over a nonempty alphabet `A`, every rectangular cylinder `z2RectCylinder pos w` equals
`cylinder (z2RectSupport pos n m) z` for some configuration `z`. -/
theorem exists_cylinder_eq_z2RectCylinder {A : Type*} [Nonempty A] (pos : ℤ × ℤ) {n m : ℕ}
    (w : Fin n × Fin m → A) :
    ∃ z : (ℤ × ℤ) → A, z2RectCylinder pos w = cylinder (z2RectSupport pos n m) z := by
  classical
  let z : (ℤ × ℤ) → A := fun p ↦
    if h : p ∈ z2RectSupport pos n m then
      w (⟨(p.1 - pos.1).natAbs, by rw [mem_z2RectSupport_iff] at h; omega⟩,
         ⟨(p.2 - pos.2).natAbs, by rw [mem_z2RectSupport_iff] at h; omega⟩)
    else Classical.arbitrary A
  refine ⟨z, Set.ext fun x ↦ ?_⟩
  rw [mem_z2RectCylinder_iff, mem_cylinder]
  refine ⟨fun hx p hp ↦ ?_, fun hx i j ↦ ?_⟩
  · have hp' := mem_z2RectSupport_iff.mp hp
    let i : Fin n := ⟨(p.1 - pos.1).natAbs, by omega⟩
    let j : Fin m := ⟨(p.2 - pos.2).natAbs, by omega⟩
    have hp_eq : p = (pos.1 + (i.1 : ℤ), pos.2 + (j.1 : ℤ)) :=
      Prod.ext (by dsimp [i]; omega) (by dsimp [j]; omega)
    calc x p = x (pos.1 + (i.1 : ℤ), pos.2 + (j.1 : ℤ)) := congrArg x hp_eq
      _ = w (i, j) := hx i j
      _ = z p := by simp only [z, hp, ↓reduceDIte]; rfl
  · let p : ℤ × ℤ := (pos.1 + i.1, pos.2 + j.1)
    have hp : p ∈ z2RectSupport pos n m := by rw [mem_z2RectSupport_iff]; dsimp [p]; omega
    have hxp := hx p hp; simp only [z, hp, ↓reduceDIte] at hxp
    exact hxp.trans (congrArg w (Prod.ext (Fin.ext (by dsimp [p]; omega))
      (Fin.ext (by dsimp [p]; omega))))

private lemma z2RectCylinder_eq_iInter {A : Type*} (pos : ℤ × ℤ) {n m : ℕ}
    (w : Fin n × Fin m → A) : z2RectCylinder pos w = ⋂ (i : Fin n) (j : Fin m),
      (fun x : (ℤ × ℤ) → A ↦ x (pos.1 + i.1, pos.2 + j.1)) ⁻¹' {w (i, j)} := by
  ext x; simp [mem_z2RectCylinder_iff]

/-- Every rectangular cylinder `z2RectCylinder pos w` is open over a discrete alphabet `A`. -/
theorem isOpen_z2RectCylinder {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (pos : ℤ × ℤ) {n m : ℕ} (w : Fin n × Fin m → A) : IsOpen (z2RectCylinder pos w) := by
  rw [z2RectCylinder_eq_iInter]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    (isOpen_discrete {w (i, j)}).preimage (continuous_apply _)

/-- Every rectangular cylinder `z2RectCylinder pos w` is closed when `A` is a `T₁` space. -/
theorem isClosed_z2RectCylinder {A : Type*} [TopologicalSpace A] [T1Space A]
    (pos : ℤ × ℤ) {n m : ℕ} (w : Fin n × Fin m → A) : IsClosed (z2RectCylinder pos w) := by
  rw [z2RectCylinder_eq_iInter]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_singleton.preimage (continuous_apply _)

/-- Over a nonempty alphabet `A`, every rectangular cylinder `z2RectCylinder pos w` is nonempty. -/
theorem z2RectCylinder_nonempty {A : Type*} [Nonempty A] (pos : ℤ × ℤ) {n m : ℕ}
    (w : Fin n × Fin m → A) : (z2RectCylinder pos w).Nonempty :=
  let ⟨z, hz⟩ := exists_cylinder_eq_z2RectCylinder pos w
  ⟨z, hz ▸ mem_cylinder.mpr fun _ _ ↦ rfl⟩

/-- Shifting a configuration by `v` translates `z2RectCylinder pos w` to `v + pos`. -/
theorem shift_mem_z2RectCylinder_iff {A : Type*} (v pos : ℤ × ℤ) {n m : ℕ}
    (w : Fin n × Fin m → A) (x : (ℤ × ℤ) → A) :
    shift v x ∈ z2RectCylinder pos w ↔ x ∈ z2RectCylinder (v + pos) w := by
  simp only [mem_z2RectCylinder_iff, shift_apply, Prod.fst_add, Prod.snd_add]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [show v + (pos.1 + (i.1 : ℤ), pos.2 + (j.1 : ℤ)) =
    (v.1 + pos.1 + i.1, v.2 + pos.2 + j.1) from
    Prod.ext (add_assoc v.1 pos.1 i.1).symm (add_assoc v.2 pos.2 j.1).symm]

/-- Coordinate transposition transforms `z2RectCylinder pos w` into the transposed cylinder at
`(pos.2, pos.1)`. -/
theorem transposeZ2Config_mem_z2RectCylinder_iff {A : Type*} (pos : ℤ × ℤ) {n m : ℕ}
    (w : Fin n × Fin m → A) (x : (ℤ × ℤ) → A) :
    transposeZ2Config x ∈ z2RectCylinder pos w ↔
      x ∈ z2RectCylinder (pos.2, pos.1) (fun p : Fin m × Fin n ↦ w (p.2, p.1)) := by
  simp only [mem_z2RectCylinder_iff, transposeZ2Config_apply]
  exact ⟨fun h j i ↦ h i j, fun h i j ↦ h j i⟩

/-! ### Discrete-alphabet attracting basins and `languageShiftCA` monotonicity -/

private lemma nonempty_interior_iff_exists_cylinder_subset {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {S : Set ((ℤ × ℤ) → A)} :
    (interior S).Nonempty ↔ ∃ (U : Finset (ℤ × ℤ)) (z : (ℤ × ℤ) → A), cylinder U z ⊆ S := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨U, z, hUz⟩ ↦
    ⟨z, interior_maximal hUz (isOpen_cylinder U z) (mem_cylinder.mpr fun _ _ ↦ rfl)⟩⟩
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp isOpen_interior x hx
  exact ⟨I, x, fun y hy ↦ interior_subset (hpi fun p hp ↦
    mem_cylinder.mp hy p (Finset.mem_coe.mp hp) ▸ (hu p hp).2)⟩

/-- Over a discrete alphabet `A`, `x ∈ attractingBasin F r` iff each coordinate `F^[n] x p`
eventually stabilizes to `r p`. -/
theorem mem_attractingBasin_z2_iff_forall_eventually {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)} {r x : (ℤ × ℤ) → A} :
    x ∈ attractingBasin F r ↔ ∀ p : ℤ × ℤ, ∃ N : ℕ, ∀ n ≥ N, F^[n] x p = r p := by
  rw [mem_attractingBasin_iff, tendsto_pi_nhds]
  simp only [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]

/-- Over a discrete alphabet `A`, `x ∈ attractingBasin F r` iff `F^[n] x` eventually agrees with
`r` on every centered box `z2Box R`. -/
theorem mem_attractingBasin_z2_iff_z2Box {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)} {r x : (ℤ × ℤ) → A} :
    x ∈ attractingBasin F r ↔ ∀ R : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ z2Box R, F^[n] x p = r p := by
  rw [mem_attractingBasin_z2_iff_forall_eventually]
  refine ⟨fun h R ↦ ?_, fun h p ↦ ?_⟩
  · choose N hN using h
    exact ⟨(z2Box R).sup N, fun n hn p hp ↦ hN p n ((Finset.le_sup (f := N) hp).trans hn)⟩
  · obtain ⟨N, hN⟩ := h (max p.1.natAbs p.2.natAbs)
    exact ⟨N, fun n hn ↦ hN n hn p (mem_z2Box_iff_max_natAbs.mpr le_rfl)⟩

/-- Because state `3` is absorbing under `languageShiftCA Pz Pe`, `x` lies in the basin of
`allThreeConfig` iff every coordinate reaches `3` at some iterate. -/
theorem mem_attractingBasin_allThreeConfig_iff {Pz Pe : ℕ} {x : (ℤ × ℤ) → Fin 4} :
    x ∈ attractingBasin (languageShiftCA Pz Pe) allThreeConfig ↔
      ∀ p : ℤ × ℤ, ∃ n : ℕ, (languageShiftCA Pz Pe)^[n] x p = 3 := by
  rw [mem_attractingBasin_z2_iff_forall_eventually]
  refine forall_congr' fun p ↦ ⟨fun ⟨N, hN⟩ ↦ ⟨N, by simpa using hN N le_rfl⟩, fun ⟨N, hN⟩ ↦
    ⟨N, fun n hn ↦ ?_⟩⟩
  rw [(Nat.sub_add_cancel hn).symm, Function.iterate_add_apply, allThreeConfig_apply]
  exact languageShiftCA_iterate_apply_of_eq_three Pz Pe (n - N) hN

/-- Shift invariance of `attractingBasin (languageShiftCA Pz Pe) allThreeConfig`. -/
theorem shift_mem_attractingBasin_allThreeConfig_iff {Pz Pe : ℕ} (v : ℤ × ℤ)
    (x : (ℤ × ℤ) → Fin 4) :
    shift v x ∈ attractingBasin (languageShiftCA Pz Pe) allThreeConfig ↔
      x ∈ attractingBasin (languageShiftCA Pz Pe) allThreeConfig := by
  have hfwd : ∀ (w : ℤ × ℤ) (y : (ℤ × ℤ) → Fin 4),
      y ∈ attractingBasin (languageShiftCA Pz Pe) allThreeConfig →
        shift w y ∈ attractingBasin (languageShiftCA Pz Pe) allThreeConfig := fun w y hy ↦ by
    rw [mem_attractingBasin_allThreeConfig_iff] at hy ⊢
    exact fun p ↦ let ⟨n, hn⟩ := hy (w + p)
      ⟨n, by rwa [languageShiftCA_iterate_shift, shift_apply]⟩
  refine ⟨fun h ↦ ?_, hfwd v x⟩
  have h' := hfwd (-v) (shift v x) h; rwa [← shift_add, add_neg_cancel, shift_zero] at h'

/-- Coordinate-transpose invariance of `attractingBasin (languageShiftCA Pz Pe) allThreeConfig`. -/
theorem transposeZ2Config_mem_attractingBasin_allThreeConfig_iff {Pz Pe : ℕ}
    (x : (ℤ × ℤ) → Fin 4) :
    transposeZ2Config x ∈ attractingBasin (languageShiftCA Pz Pe) allThreeConfig ↔
      x ∈ attractingBasin (languageShiftCA Pz Pe) allThreeConfig := by
  have hfwd : ∀ y : (ℤ × ℤ) → Fin 4,
      y ∈ attractingBasin (languageShiftCA Pz Pe) allThreeConfig →
        transposeZ2Config y ∈ attractingBasin (languageShiftCA Pz Pe) allThreeConfig :=
    fun y hy ↦ by
      rw [mem_attractingBasin_allThreeConfig_iff] at hy ⊢
      exact fun p ↦ let ⟨n, hn⟩ := hy (p.2, p.1)
        ⟨n, by rwa [languageShiftCA_iterate_transposeZ2Config, transposeZ2Config_apply]⟩
  exact ⟨fun h ↦ transposeZ2Config_transposeZ2Config x ▸ hfwd (transposeZ2Config x) h, hfwd x⟩

/-- Iterated joint monotonicity of `languageShiftCA` in configurations and inverse thresholds. -/
theorem LangBitwiseLe.languageShiftCA_iterate_of_le {Pz Pz' Pe Pe' : ℕ} (n : ℕ)
    {x y : (ℤ × ℤ) → Fin 4} (hPz : Pz' ≤ Pz) (hPe : Pe' ≤ Pe) (hxy : LangBitwiseLe x y) :
    LangBitwiseLe ((arxiv_2304_01229.languageShiftCA Pz Pe)^[n] x)
      ((arxiv_2304_01229.languageShiftCA Pz' Pe')^[n] y) := by
  induction n generalizing x y with
  | zero => exact hxy
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (hxy.languageShiftCA_of_le hPz hPe)

/-- Monotonicity transfer for `attractingBasin (languageShiftCA Pz Pe) allThreeConfig` under
`Pz' ≤ Pz`, `Pe' ≤ Pe`, and `LangBitwiseLe x y`. -/
theorem mem_attractingBasin_allThreeConfig_of_le {Pz Pz' Pe Pe' : ℕ} {x y : (ℤ × ℤ) → Fin 4}
    (hPz : Pz' ≤ Pz) (hPe : Pe' ≤ Pe) (hxy : LangBitwiseLe x y)
    (hx : x ∈ attractingBasin (languageShiftCA Pz Pe) allThreeConfig) :
    y ∈ attractingBasin (languageShiftCA Pz' Pe') allThreeConfig := by
  rw [mem_attractingBasin_allThreeConfig_iff] at hx ⊢
  intro p; obtain ⟨n, hn⟩ := hx p
  obtain ⟨hdiv, hmod⟩ := hxy.languageShiftCA_iterate_of_le n hPz hPe p
  rw [hn] at hdiv hmod; exact ⟨n, Fin.ext (by omega)⟩

/-! ### Exterior `0`-barrier lemma and cylinder exclusion for threshold `≥ 4` -/

private lemma card_filter_unit_Icc_le_one {M : ℕ} {a : ℤ} (ha : (M : ℤ) < |a|) :
    ((Finset.Icc (-1 : ℤ) 1).filter fun t ↦ |a + t| ≤ (M : ℤ)).card ≤ 1 := by
  rcases lt_abs.mp ha with hpos | hneg
  · refine (Finset.card_le_card (t := {-1}) fun t ht ↦ ?_).trans (by simp)
    obtain ⟨ht1, htM⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_Icc] at ht1; rw [abs_le] at htM; exact Finset.mem_singleton.mpr (by omega)
  · refine (Finset.card_le_card (t := {1}) fun t ht ↦ ?_).trans (by simp)
    obtain ⟨ht1, htM⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_Icc] at ht1; rw [abs_le] at htM; exact Finset.mem_singleton.mpr (by omega)

/-- For any `M : ℕ` and `q ∉ z2Box M`, at most `3` offsets in `z2Box 1` map `q` into `z2Box M`. -/
theorem card_filter_add_mem_z2Box_le_three {M : ℕ} {q : ℤ × ℤ} (hq : q ∉ z2Box M) :
    ((z2Box 1).filter fun u ↦ q + u ∈ z2Box M).card ≤ 3 := by
  rw [mem_z2Box_iff, not_and_or, not_le, not_le] at hq
  rcases hq with hq1 | hq2
  · let A := (Finset.Icc (-1 : ℤ) 1).filter fun t ↦ |q.1 + t| ≤ (M : ℤ)
    refine (Finset.card_le_card (t := A ×ˢ Finset.Icc (-1 : ℤ) 1) fun u hu ↦ ?_).trans ?_
    · obtain ⟨hu1, huM⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu1_fst, hu1_snd⟩ := mem_z2Box_iff.mp hu1
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr (abs_le.mp hu1_fst), (mem_z2Box_iff.mp huM).1⟩,
        Finset.mem_Icc.mpr (abs_le.mp hu1_snd)⟩
    · rw [Finset.card_product, Int.card_Icc]
      exact Nat.mul_le_mul_right _ (card_filter_unit_Icc_le_one hq1)
  · let B := (Finset.Icc (-1 : ℤ) 1).filter fun t ↦ |q.2 + t| ≤ (M : ℤ)
    refine (Finset.card_le_card (t := Finset.Icc (-1 : ℤ) 1 ×ˢ B) fun u hu ↦ ?_).trans ?_
    · obtain ⟨hu1, huM⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu1_fst, hu1_snd⟩ := mem_z2Box_iff.mp hu1
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hu1_fst),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hu1_snd), (mem_z2Box_iff.mp huM).2⟩⟩
    · rw [Finset.card_product, Int.card_Icc]
      exact Nat.mul_le_mul_left _ (card_filter_unit_Icc_le_one hq2)

private lemma div_two_languageShiftCA_iterate_eq_zero_of_div_two_eq_zero_outside {Pz Pe M : ℕ}
    (hPz : 4 ≤ Pz) {x : (ℤ × ℤ) → Fin 4} (hx : ∀ q, q ∉ z2Box M → (x q).1 / 2 = 0) (n : ℕ) :
    ∀ q, q ∉ z2Box M → (((languageShiftCA Pz Pe)^[n] x) q).1 / 2 = 0 := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    refine ih fun q hq ↦ ?_
    have hsig : sigmaZero x q ≤ 3 := by
      rw [sigmaZero_eq_sum_z2Box]
      refine (Finset.sum_le_sum fun u _ ↦ show (x (q + u)).1 / 2 ≤
          if q + u ∈ z2Box M then 1 else 0 by
        split_ifs with hmem
        · omega
        · rw [hx (q + u) hmem]).trans ?_
      rw [Finset.sum_boole, Nat.cast_id]
      exact card_filter_add_mem_z2Box_le_three hq
    rw [div_two_languageShiftCA_apply]; have hx0 := hx q hq; split_ifs with hcond <;> omega

/-- Exterior high-order bit barrier: when `4 ≤ Pz` and `x` vanishes outside `z2Box M`, every
iterate `(languageShiftCA Pz Pe)^[n] x` keeps `/ 2 = 0` outside `z2Box M`. -/
theorem div_two_languageShiftCA_iterate_eq_zero_of_eq_zero_outside_z2Box {Pz M : ℕ} (Pe : ℕ)
    (hPz : 4 ≤ Pz) {x : (ℤ × ℤ) → Fin 4} (hx : ∀ q, q ∉ z2Box M → x q = 0)
    (n : ℕ) {q : ℤ × ℤ} (hq : q ∉ z2Box M) :
    ((languageShiftCA Pz Pe)^[n] x q).1 / 2 = 0 :=
  div_two_languageShiftCA_iterate_eq_zero_of_div_two_eq_zero_outside hPz
    (fun r hr ↦ by simp [hx r hr]) n q hq

/-- Exterior low-order bit barrier: when `4 ≤ Pe` and `x` vanishes outside `z2Box M`, every
iterate `(languageShiftCA Pz Pe)^[n] x` keeps `% 2 = 0` outside `z2Box M`. -/
theorem mod_two_languageShiftCA_iterate_eq_zero_of_eq_zero_outside_z2Box (Pz : ℕ) {Pe M : ℕ}
    (hPe : 4 ≤ Pe) {x : (ℤ × ℤ) → Fin 4} (hx : ∀ q, q ∉ z2Box M → x q = 0)
    (n : ℕ) {q : ℤ × ℤ} (hq : q ∉ z2Box M) :
    ((languageShiftCA Pz Pe)^[n] x q).1 % 2 = 0 := by
  have h := div_two_languageShiftCA_iterate_eq_zero_of_div_two_eq_zero_outside (Pe := Pz) hPe
    (x := swapLangConfig x) (fun r hr ↦ by simp [hx r hr]) n q hq
  rwa [← swapLangConfig_languageShiftCA_iterate, swapLangConfig_apply, div_two_swapLangState] at h

private lemma iterate_ne_three_outside_z2Box_of_four_le {Pz Pe M : ℕ} (h : 4 ≤ Pz ∨ 4 ≤ Pe)
    {x : (ℤ × ℤ) → Fin 4} (hx : ∀ q, q ∉ z2Box M → x q = 0) (n : ℕ) {q : ℤ × ℤ}
    (hq : q ∉ z2Box M) : (languageShiftCA Pz Pe)^[n] x q ≠ 3 := by
  intro h3
  rcases h with hPz | hPe
  · have h0 := div_two_languageShiftCA_iterate_eq_zero_of_eq_zero_outside_z2Box Pe hPz hx n hq
    rw [h3] at h0; omega
  · have h0 := mod_two_languageShiftCA_iterate_eq_zero_of_eq_zero_outside_z2Box Pz hPe hx n hq
    rw [h3] at h0; omega

/-- Whenever `4 ≤ Pz ∨ 4 ≤ Pe`, no symbolic cylinder `cylinder U z` lies in
`attractingBasin (languageShiftCA Pz Pe) allThreeConfig`. -/
theorem not_cylinder_subset_attractingBasin_allThreeConfig_of_four_le {Pz Pe : ℕ}
    (h : 4 ≤ Pz ∨ 4 ≤ Pe) (U : Finset (ℤ × ℤ)) (z : (ℤ × ℤ) → Fin 4) :
    ¬ cylinder U z ⊆ attractingBasin (languageShiftCA Pz Pe) allThreeConfig := by
  intro hsub
  obtain ⟨M, hM⟩ := exists_subset_z2Box U
  let x : (ℤ × ℤ) → Fin 4 := fun p ↦ if p ∈ U then z p else 0
  have hx_cyl : x ∈ cylinder U z := mem_cylinder.mpr fun p hp ↦ by simp [x, hp]
  have hx_ext : ∀ q, q ∉ z2Box M → x q = 0 := fun q hq ↦ by
    have hqU : q ∉ U := fun hqU ↦ hq (hM hqU); simp [x, hqU]
  have hq : (((M : ℤ) + 1, (0 : ℤ))) ∉ z2Box M := by
    rw [mem_z2Box_iff, not_and_or, abs_le]; left; dsimp; omega
  obtain ⟨n, hn⟩ := mem_attractingBasin_allThreeConfig_iff.mp (hsub hx_cyl) ((M : ℤ) + 1, 0)
  exact iterate_ne_three_outside_z2Box_of_four_le h hx_ext n hq hn

/-- Whenever `4 ≤ Pz ∨ 4 ≤ Pe`, no rectangular cylinder `z2RectCylinder pos w` lies in
`attractingBasin (languageShiftCA Pz Pe) allThreeConfig`. -/
theorem not_z2RectCylinder_subset_attractingBasin_allThreeConfig_of_four_le {Pz Pe : ℕ}
    (h : 4 ≤ Pz ∨ 4 ≤ Pe) (pos : ℤ × ℤ) {n m : ℕ} (w : Fin n × Fin m → Fin 4) :
    ¬ z2RectCylinder pos w ⊆ attractingBasin (languageShiftCA Pz Pe) allThreeConfig := by
  obtain ⟨z, hz⟩ := exists_cylinder_eq_z2RectCylinder pos w
  exact hz ▸ not_cylinder_subset_attractingBasin_allThreeConfig_of_four_le h
    (z2RectSupport pos n m) z

/-- Whenever `4 < Pz ∨ 4 < Pe`, no rectangular cylinder `z2RectCylinder pos w` lies in
`attractingBasin (languageShiftCA Pz Pe) allThreeConfig`. -/
theorem not_z2RectCylinder_subset_attractingBasin_allThreeConfig_of_four_lt {Pz Pe : ℕ}
    (h : 4 < Pz ∨ 4 < Pe) (pos : ℤ × ℤ) {n m : ℕ} (w : Fin n × Fin m → Fin 4) :
    ¬ z2RectCylinder pos w ⊆ attractingBasin (languageShiftCA Pz Pe) allThreeConfig :=
  not_z2RectCylinder_subset_attractingBasin_allThreeConfig_of_four_le (h.imp le_of_lt le_of_lt)
    pos w

/-! ### Fixed-point basin cylinder exclusion for `r ≠ allThreeConfig` -/

private lemma card_le_sigmaZero_and_sigmaOne_of_eq_three {y : (ℤ × ℤ) → Fin 4} {p : ℤ × ℤ}
    {S : Finset (ℤ × ℤ)} (hS_sub : S ⊆ z2Box 1) (hS3 : ∀ u ∈ S, y (p + u) = 3) :
    S.card ≤ sigmaZero y p ∧ S.card ≤ sigmaOne y p := by
  have h0 : ∑ u ∈ S, (y (p + u)).1 / 2 = S.card :=
    (Finset.sum_congr rfl fun u hu ↦ by rw [hS3 u hu]).trans (by simp)
  have h1 : ∑ u ∈ S, (y (p + u)).1 % 2 = S.card :=
    (Finset.sum_congr rfl fun u hu ↦ by rw [hS3 u hu]).trans (by simp)
  exact ⟨sigmaZero_eq_sum_z2Box y p ▸ h0.symm.le.trans (Finset.sum_le_sum_of_subset hS_sub),
    sigmaOne_eq_sum_z2Box y p ▸ h1.symm.le.trans (Finset.sum_le_sum_of_subset hS_sub)⟩

/-- For any threshold parameters `Pz, Pe : ℕ` and any fixed point `r ≠ allThreeConfig` of
`languageShiftCA Pz Pe`, `attractingBasin (languageShiftCA Pz Pe) r` contains no cylinder. -/
theorem not_cylinder_subset_attractingBasin_of_ne_allThreeConfig {Pz Pe : ℕ}
    {r : (ℤ × ℤ) → Fin 4} (hr : Function.IsFixedPt (languageShiftCA Pz Pe) r)
    (hne : r ≠ allThreeConfig) (U : Finset (ℤ × ℤ)) (z : (ℤ × ℤ) → Fin 4) :
    ¬ cylinder U z ⊆ attractingBasin (languageShiftCA Pz Pe) r := by
  intro hsub
  let xPlus : (ℤ × ℤ) → Fin 4 := fun p ↦ if p ∈ U then z p else 3
  have hxPlus_mem : xPlus ∈ attractingBasin (languageShiftCA Pz Pe) r :=
    hsub (mem_cylinder.mpr fun p hp ↦ by simp [xPlus, hp])
  have hr_three_outside : ∀ q, q ∉ U → r q = 3 := fun q hq ↦ by
    obtain ⟨N, hN⟩ := mem_attractingBasin_z2_iff_forall_eventually.mp hxPlus_mem q
    exact (hN N le_rfl).symm.trans
      (languageShiftCA_iterate_apply_of_eq_three Pz Pe N (show xPlus q = 3 by simp [xPlus, hq]))
  obtain ⟨p₀, hp₀_ne⟩ : ∃ p₀, r p₀ ≠ 3 := by
    by_contra hnot; push Not at hnot; exact hne (funext hnot)
  have hp₀_U : p₀ ∈ U := by by_contra hp₀_not; exact hp₀_ne (hr_three_outside p₀ hp₀_not)
  obtain ⟨q₀, hq₀S, hq₀_max⟩ := Finset.exists_max_image (U.filter fun p ↦ r p ≠ 3)
    (fun p : ℤ × ℤ ↦ 3 * p.1 + p.2) ⟨p₀, Finset.mem_filter.mpr ⟨hp₀_U, hp₀_ne⟩⟩
  have hq₀_ne : r q₀ ≠ 3 := (Finset.mem_filter.mp hq₀S).2
  let W : Finset (ℤ × ℤ) := {(1, -1), (1, 0), (1, 1), (0, 1)}
  have hW_sub : W ⊆ z2Box 1 := fun u hu ↦ by
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp
  have hr_W : ∀ u ∈ W, r (q₀ + u) = 3 := fun u hu ↦ by
    have hgt : 3 * q₀.1 + q₀.2 < 3 * (q₀ + u).1 + (q₀ + u).2 := by
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp <;> omega
    by_cases hqu : q₀ + u ∈ U
    · by_contra hne3
      exact (not_le_of_gt hgt) (hq₀_max (q₀ + u) (Finset.mem_filter.mpr ⟨hqu, hne3⟩))
    · exact hr_three_outside (q₀ + u) hqu
  obtain ⟨hsig0_ge, hsig1_ge⟩ := card_le_sigmaZero_and_sigmaOne_of_eq_three hW_sub hr_W
  have hW_card : W.card = 4 := by decide
  rw [hW_card] at hsig0_ge hsig1_ge
  have h4 : 4 ≤ Pz ∨ 4 ≤ Pe := by
    have hfix_q₀ : languageShiftCA Pz Pe r q₀ = r q₀ := congrFun hr.eq q₀
    have hval_ne : (r q₀).1 ≠ 3 := fun hv ↦ hq₀_ne (Fin.ext hv)
    rcases (show (r q₀).1 / 2 = 0 ∨ (r q₀).1 % 2 = 0 by omega) with hdiv0 | hmod0
    · left; have hstep := div_two_languageShiftCA_apply Pz Pe r q₀
      rw [hfix_q₀, hdiv0] at hstep; split_ifs at hstep with hcond <;> omega
    · right; have hstep := mod_two_languageShiftCA_apply Pz Pe r q₀
      rw [hfix_q₀, hmod0] at hstep; split_ifs at hstep with hcond <;> omega
  obtain ⟨M, hM⟩ := exists_subset_z2Box U
  let xMinus : (ℤ × ℤ) → Fin 4 := fun p ↦ if p ∈ U then z p else 0
  have hxMinus_mem : xMinus ∈ attractingBasin (languageShiftCA Pz Pe) r :=
    hsub (mem_cylinder.mpr fun p hp ↦ by simp [xMinus, hp])
  have hxMinus_ext : ∀ q, q ∉ z2Box M → xMinus q = 0 := fun q hq ↦ by
    have hqU : q ∉ U := fun hqU ↦ hq (hM hqU); simp [xMinus, hqU]
  have hq₁_box : (((M : ℤ) + 1, (0 : ℤ))) ∉ z2Box M := by
    rw [mem_z2Box_iff, not_and_or, abs_le]; left; dsimp; omega
  obtain ⟨N, hN⟩ := mem_attractingBasin_z2_iff_forall_eventually.mp hxMinus_mem ((M : ℤ) + 1, 0)
  exact iterate_ne_three_outside_z2Box_of_four_le h4 hxMinus_ext N hq₁_box
    ((hN N le_rfl).trans (hr_three_outside _ fun hq₁U ↦ hq₁_box (hM hq₁U)))

/-- For any `Pz, Pe : ℕ` and any fixed point `r ≠ allThreeConfig` of `languageShiftCA Pz Pe`, no
rectangular cylinder `z2RectCylinder pos w` lies in `attractingBasin (languageShiftCA Pz Pe) r`. -/
theorem not_z2RectCylinder_subset_attractingBasin_of_ne_allThreeConfig {Pz Pe : ℕ}
    {r : (ℤ × ℤ) → Fin 4} (hr : Function.IsFixedPt (languageShiftCA Pz Pe) r)
    (hne : r ≠ allThreeConfig) (pos : ℤ × ℤ) {n m : ℕ} (w : Fin n × Fin m → Fin 4) :
    ¬ z2RectCylinder pos w ⊆ attractingBasin (languageShiftCA Pz Pe) r := by
  obtain ⟨z, hz⟩ := exists_cylinder_eq_z2RectCylinder pos w
  exact hz ▸ not_cylinder_subset_attractingBasin_of_ne_allThreeConfig hr hne
    (z2RectSupport pos n m) z

/-- For any `Pz, Pe : ℕ` and any fixed point `r ≠ allThreeConfig` of `languageShiftCA Pz Pe`, the
interior of `attractingBasin (languageShiftCA Pz Pe) r` is empty. -/
theorem interior_attractingBasin_eq_empty_of_ne_allThreeConfig {Pz Pe : ℕ}
    {r : (ℤ × ℤ) → Fin 4} (hr : Function.IsFixedPt (languageShiftCA Pz Pe) r)
    (hne : r ≠ allThreeConfig) :
    interior (attractingBasin (languageShiftCA Pz Pe) r) = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp fun hne_int ↦
    let ⟨U, z, hUz⟩ := nonempty_interior_iff_exists_cylinder_subset.mp hne_int
    not_cylinder_subset_attractingBasin_of_ne_allThreeConfig hr hne U z hUz

/-! ### Single-cell `[3]` cylinder behavior at `(1, 1)` versus `(9, 9)` -/

/-- Single-cell `1 × 1` pattern `[3]` taking value `3 : Fin 4`. -/
def patThree1x1 : Fin 1 × Fin 1 → Fin 4 := fun _ ↦ 3

/-- Definitional expansion of `patThree1x1`. -/
theorem patThree1x1_def : patThree1x1 = fun _ ↦ (3 : Fin 4) := rfl

@[simp, grind =]
theorem patThree1x1_apply (p : Fin 1 × Fin 1) : patThree1x1 p = 3 := rfl

private lemma languageShiftCA_eq_three_of_finset_neighbors {k : ℕ} {y : (ℤ × ℤ) → Fin 4}
    {p : ℤ × ℤ} {S : Finset (ℤ × ℤ)} (hS_sub : S ⊆ z2Box 1) (hcard : k ≤ S.card)
    (hS3 : ∀ u ∈ S, y (p + u) = 3) : languageShiftCA k k y p = 3 := by
  obtain ⟨hs0, hs1⟩ := card_le_sigmaZero_and_sigmaOne_of_eq_three hS_sub hS3
  have h0 := hcard.trans hs0; have h1 := hcard.trans hs1
  have hdiv : (languageShiftCA k k y p).1 / 2 = 1 := by
    rw [div_two_languageShiftCA_apply]; simp [h0]
  have hmod : (languageShiftCA k k y p).1 % 2 = 1 := by
    rw [mod_two_languageShiftCA_apply]; simp [h1]
  exact Fin.ext (by omega)

private def clampUnitStep (z : ℤ) : ℤ := if 0 < z then -1 else if z < 0 then 1 else 0

private lemma abs_clampUnitStep_le_one (z : ℤ) : |clampUnitStep z| ≤ 1 := by
  dsimp [clampUnitStep]; rw [abs_le]; split_ifs <;> omega

private lemma abs_add_clampUnitStep_le {n : ℕ} {z : ℤ} (hz : |z| ≤ (n : ℤ) + 1) :
    |z + clampUnitStep z| ≤ (n : ℤ) := by
  dsimp [clampUnitStep]; rw [abs_le] at hz ⊢; split_ifs <;> omega

private lemma languageShiftCA_one_one_iterate_eq_three_on_z2Box {x : (ℤ × ℤ) → Fin 4}
    (hx0 : x (0, 0) = 3) (n : ℕ) : ∀ p ∈ z2Box n, (languageShiftCA 1 1)^[n] x p = 3 := by
  induction n with
  | zero =>
    intro p hp; rw [mem_z2Box_iff, Nat.cast_zero, abs_le, abs_le] at hp
    simpa [show p = (0, 0) from Prod.ext (by omega) (by omega)] using hx0
  | succ n ih =>
    intro p hp; rw [Function.iterate_succ_apply']
    obtain ⟨hp1, hp2⟩ := mem_z2Box_iff.mp hp
    rw [Nat.cast_add, Nat.cast_one] at hp1 hp2
    let u : ℤ × ℤ := (clampUnitStep p.1, clampUnitStep p.2)
    have hu_box : u ∈ z2Box 1 := mem_z2Box_iff.mpr
      ⟨by simpa [u] using abs_clampUnitStep_le_one p.1,
       by simpa [u] using abs_clampUnitStep_le_one p.2⟩
    have hpu_box : p + u ∈ z2Box n :=
      mem_z2Box_iff.mpr ⟨abs_add_clampUnitStep_le hp1, abs_add_clampUnitStep_le hp2⟩
    exact languageShiftCA_eq_three_of_finset_neighbors (S := {u})
      (Finset.singleton_subset_iff.mpr hu_box) (by simp)
      fun v hv ↦ Finset.mem_singleton.mp hv ▸ ih (p + u) hpu_box

/-- At `(Pz, Pe) = (1, 1)`, every single-cell `[3]` cylinder `z2RectCylinder pos patThree1x1` is
contained in `attractingBasin (languageShiftCA 1 1) allThreeConfig`. -/
theorem z2RectCylinder_patThree1x1_subset_attractingBasin_one_one (pos : ℤ × ℤ) :
    z2RectCylinder pos patThree1x1 ⊆ attractingBasin (languageShiftCA 1 1) allThreeConfig := by
  intro x hx
  rw [← shift_mem_attractingBasin_allThreeConfig_iff pos, mem_attractingBasin_allThreeConfig_iff]
  have hx0 : shift pos x (0, 0) = 3 := by
    have heq : pos + (0, 0) = (pos.1 + 0, pos.2 + 0) := Prod.ext rfl rfl
    simpa [shift_apply, heq] using mem_z2RectCylinder_iff.mp hx 0 0
  exact fun p ↦ ⟨max p.1.natAbs p.2.natAbs,
    languageShiftCA_one_one_iterate_eq_three_on_z2Box hx0 _ p (mem_z2Box_iff_max_natAbs.mpr le_rfl)⟩

/-- At `(Pz, Pe) = (9, 9)`, `languageShiftCA 9 9` fixes every configuration, so the attracting
basin of any configuration `r` is `{r}`. -/
theorem attractingBasin_languageShiftCA_nine_nine (r : (ℤ × ℤ) → Fin 4) :
    attractingBasin (languageShiftCA 9 9) r = {r} := by
  ext x; rw [mem_attractingBasin_z2_iff_forall_eventually, Set.mem_singleton_iff]
  simp_rw [show ∀ n : ℕ, (languageShiftCA 9 9)^[n] x = x from
    fun n ↦ (isFixedPt_languageShiftCA_nine_nine x).iterate n]
  exact ⟨fun h ↦ funext fun p ↦ let ⟨N, hN⟩ := h p; hN N le_rfl,
    fun h p ↦ ⟨0, fun _ _ ↦ congrFun h p⟩⟩

/-- Configuration equal to `3` at `(0, 0)` and `0` at every nonzero lattice site. -/
def singleThreeZeroConfig : (ℤ × ℤ) → Fin 4 := fun p ↦ if p = (0, 0) then 3 else 0

/-- Definitional expansion of `singleThreeZeroConfig`. -/
theorem singleThreeZeroConfig_def :
    singleThreeZeroConfig = fun p : ℤ × ℤ ↦ if p = (0, 0) then (3 : Fin 4) else 0 := rfl

@[simp, grind =]
theorem singleThreeZeroConfig_apply (p : ℤ × ℤ) :
    singleThreeZeroConfig p = if p = (0, 0) then 3 else 0 := rfl

/-- `singleThreeZeroConfig` belongs to `z2RectCylinder (0, 0) patThree1x1`. -/
theorem singleThreeZeroConfig_mem_z2RectCylinder :
    singleThreeZeroConfig ∈ z2RectCylinder (0, 0) patThree1x1 := by
  rw [mem_z2RectCylinder_iff]; intro i j; fin_cases i; fin_cases j; simp

/-- `singleThreeZeroConfig` does not belong to `attractingBasin (languageShiftCA 9 9)
allThreeConfig`. -/
theorem singleThreeZeroConfig_not_mem_attractingBasin_nine_nine :
    singleThreeZeroConfig ∉ attractingBasin (languageShiftCA 9 9) allThreeConfig := by
  rw [attractingBasin_languageShiftCA_nine_nine, Set.mem_singleton_iff]
  intro h; have h10 := congrFun h (1, 0); simp at h10

/-- At `(Pz, Pe) = (9, 9)`, `z2RectCylinder (0, 0) patThree1x1` is not contained in
`attractingBasin (languageShiftCA 9 9) allThreeConfig`. -/
theorem not_z2RectCylinder_patThree1x1_subset_attractingBasin_nine_nine :
    ¬ z2RectCylinder (0, 0) patThree1x1 ⊆ attractingBasin (languageShiftCA 9 9) allThreeConfig :=
  fun hsub ↦ singleThreeZeroConfig_not_mem_attractingBasin_nine_nine
    (hsub singleThreeZeroConfig_mem_z2RectCylinder)

/-! ### Domino and tromino `[3]` cylinders at `(2, 2)` and `(3, 3)` and sharp `iff` theorems -/

/-- Horizontal `2 × 1` domino pattern `[33]` of state `3`. -/
def patThreeHoriz2 : Fin 2 × Fin 1 → Fin 4 := fun _ ↦ 3

/-- Definitional expansion of `patThreeHoriz2`. -/
theorem patThreeHoriz2_def : patThreeHoriz2 = fun _ ↦ (3 : Fin 4) := rfl

@[simp, grind =]
theorem patThreeHoriz2_apply (p : Fin 2 × Fin 1) : patThreeHoriz2 p = 3 := rfl

/-- Vertical `1 × 2` domino pattern `[3; 3]` of state `3`. -/
def patThreeVert2 : Fin 1 × Fin 2 → Fin 4 := fun _ ↦ 3

/-- Definitional expansion of `patThreeVert2`. -/
theorem patThreeVert2_def : patThreeVert2 = fun _ ↦ (3 : Fin 4) := rfl

@[simp, grind =]
theorem patThreeVert2_apply (p : Fin 1 × Fin 2) : patThreeVert2 p = 3 := rfl

/-- Horizontal `3 × 1` tromino pattern `[333]` of state `3`. -/
def patThreeHoriz3 : Fin 3 × Fin 1 → Fin 4 := fun _ ↦ 3

/-- Definitional expansion of `patThreeHoriz3`. -/
theorem patThreeHoriz3_def : patThreeHoriz3 = fun _ ↦ (3 : Fin 4) := rfl

@[simp, grind =]
theorem patThreeHoriz3_apply (p : Fin 3 × Fin 1) : patThreeHoriz3 p = 3 := rfl

/-- Vertical `1 × 3` tromino pattern `[3; 3; 3]` of state `3`. -/
def patThreeVert3 : Fin 1 × Fin 3 → Fin 4 := fun _ ↦ 3

/-- Definitional expansion of `patThreeVert3`. -/
theorem patThreeVert3_def : patThreeVert3 = fun _ ↦ (3 : Fin 4) := rfl

@[simp, grind =]
theorem patThreeVert3_apply (p : Fin 1 × Fin 3) : patThreeVert3 p = 3 := rfl

private lemma languageShiftCA_two_two_eq_three_of_two_neighbors {y : (ℤ × ℤ) → Fin 4}
    {p u₁ u₂ : ℤ × ℤ} (hu₁ : u₁ ∈ z2Box 1) (hu₂ : u₂ ∈ z2Box 1) (hne : u₁ ≠ u₂)
    (h₁ : y (p + u₁) = 3) (h₂ : y (p + u₂) = 3) : languageShiftCA 2 2 y p = 3 := by
  classical
  refine languageShiftCA_eq_three_of_finset_neighbors (S := {u₁, u₂})
    (fun u hu ↦ ?_) (by rw [Finset.card_pair hne]) fun u hu ↦ ?_
  · rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hu₁
    · exact Finset.mem_singleton.mp hu' ▸ hu₂
  · rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact h₁
    · exact Finset.mem_singleton.mp hu' ▸ h₂

private lemma languageShiftCA_three_three_eq_three_of_three_neighbors {y : (ℤ × ℤ) → Fin 4}
    {p u₁ u₂ u₃ : ℤ × ℤ} (hu₁ : u₁ ∈ z2Box 1) (hu₂ : u₂ ∈ z2Box 1) (hu₃ : u₃ ∈ z2Box 1)
    (h₁₂ : u₁ ≠ u₂) (h₁₃ : u₁ ≠ u₃) (h₂₃ : u₂ ≠ u₃)
    (h₁ : y (p + u₁) = 3) (h₂ : y (p + u₂) = 3) (h₃ : y (p + u₃) = 3) :
    languageShiftCA 3 3 y p = 3 := by
  classical
  have hcard : ({u₁, u₂, u₃} : Finset (ℤ × ℤ)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₁₃]), Finset.card_pair h₂₃]
  refine languageShiftCA_eq_three_of_finset_neighbors (S := {u₁, u₂, u₃})
    (fun u hu ↦ ?_) (by omega) fun u hu ↦ ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption

private lemma languageShiftCA_two_two_horiz_widen {a b c d : ℤ} (hab : a ≤ b) (hcd : c + 1 ≤ d)
    {y : (ℤ × ℤ) → Fin 4}
    (hy : ∀ q : ℤ × ℤ, a ≤ q.1 → q.1 ≤ b → c ≤ q.2 → q.2 ≤ d → y q = 3)
    {p : ℤ × ℤ} (hp1a : a - 1 ≤ p.1) (hp1b : p.1 ≤ b + 1) (hp2c : c ≤ p.2) (hp2d : p.2 ≤ d) :
    languageShiftCA 2 2 y p = 3 := by
  let dx : ℤ := if p.1 < a then 1 else if b < p.1 then -1 else 0
  let dy : ℤ := if p.2 < d then 1 else -1
  have hdx_abs : |dx| ≤ 1 := by dsimp [dx]; split_ifs <;> simp
  have hdy_abs : |dy| ≤ 1 := by dsimp [dy]; split_ifs <;> simp
  have hdy_ne : (0 : ℤ) ≠ dy := by dsimp [dy]; split_ifs <;> simp
  have hpx_a : a ≤ p.1 + dx := by dsimp [dx]; split_ifs <;> omega
  have hpx_b : p.1 + dx ≤ b := by dsimp [dx]; split_ifs <;> omega
  have hpy_c : c ≤ p.2 + dy := by dsimp [dy]; split_ifs <;> omega
  have hpy_d : p.2 + dy ≤ d := by dsimp [dy]; split_ifs <;> omega
  exact languageShiftCA_two_two_eq_three_of_two_neighbors
    (u₁ := (dx, 0)) (u₂ := (dx, dy))
    (mem_z2Box_iff.mpr ⟨hdx_abs, by simp⟩) (mem_z2Box_iff.mpr ⟨hdx_abs, hdy_abs⟩)
    (fun h ↦ hdy_ne (Prod.mk.inj h).2)
    (hy _ (by simpa using hpx_a) (by simpa using hpx_b) (by simpa using hp2c) (by simpa using hp2d))
    (hy _ (by simpa using hpx_a) (by simpa using hpx_b) (by simpa using hpy_c)
      (by simpa using hpy_d))

private lemma languageShiftCA_two_two_vert_widen {a b c d : ℤ} (hab : a + 1 ≤ b) (hcd : c ≤ d)
    {y : (ℤ × ℤ) → Fin 4}
    (hy : ∀ q : ℤ × ℤ, a ≤ q.1 → q.1 ≤ b → c ≤ q.2 → q.2 ≤ d → y q = 3)
    {p : ℤ × ℤ} (hp1a : a ≤ p.1) (hp1b : p.1 ≤ b) (hp2c : c - 1 ≤ p.2) (hp2d : p.2 ≤ d + 1) :
    languageShiftCA 2 2 y p = 3 := by
  have h := languageShiftCA_two_two_horiz_widen hcd hab (y := transposeZ2Config y)
    (fun q hq1c hq1d hq2a hq2b ↦ hy (q.2, q.1) hq2a hq2b hq1c hq1d)
    (p := (p.2, p.1)) hp2c hp2d hp1a hp1b
  rwa [languageShiftCA_transposeZ2Config, transposeZ2Config_apply] at h

private lemma languageShiftCA_two_two_iterate_odd_eq_three {x : (ℤ × ℤ) → Fin 4}
    (hx0 : x (0, 0) = 3) (hx1 : x (1, 0) = 3) (n : ℕ) :
    ∀ p : ℤ × ℤ, -(n : ℤ) ≤ p.1 → p.1 ≤ 1 + (n : ℤ) → -1 - (n : ℤ) ≤ p.2 → p.2 ≤ 1 + (n : ℤ) →
      (languageShiftCA 2 2)^[1 + 2 * n] x p = 3 := by
  induction n with
  | zero =>
    intro p hp1a hp1b hp2c hp2d
    simp only [Nat.cast_zero, neg_zero, add_zero, sub_zero, mul_zero, Function.iterate_one] at *
    exact languageShiftCA_two_two_vert_widen (a := 0) (b := 1) (c := 0) (d := 0)
      (by omega) le_rfl (fun q hq1a hq1b hq2c hq2d ↦ by
        have hq2 : q.2 = 0 := by omega
        rcases (show q.1 = 0 ∨ q.1 = 1 by omega) with hq1 | hq1
        · rw [show q = (0, 0) from Prod.ext hq1 hq2]; exact hx0
        · rw [show q = (1, 0) from Prod.ext hq1 hq2]; exact hx1) hp1a hp1b hp2c hp2d
  | succ n ih =>
    intro p hp1a hp1b hp2c hp2d
    rw [show 1 + 2 * (n + 1) = 1 + (1 + (1 + 2 * n)) by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    exact languageShiftCA_two_two_vert_widen (by omega) (by omega)
      (fun q hq1a hq1b hq2c hq2d ↦
        languageShiftCA_two_two_horiz_widen (by omega) (by omega) ih hq1a hq1b hq2c hq2d)
      (by omega) (by omega) (by omega) (by omega)

/-- At `(Pz, Pe) = (2, 2)`, every horizontal domino cylinder `z2RectCylinder pos patThreeHoriz2`
is contained in `attractingBasin (languageShiftCA 2 2) allThreeConfig`. -/
theorem z2RectCylinder_patThreeHoriz2_subset_attractingBasin_two_two (pos : ℤ × ℤ) :
    z2RectCylinder pos patThreeHoriz2 ⊆ attractingBasin (languageShiftCA 2 2) allThreeConfig := by
  intro x hx
  rw [← shift_mem_attractingBasin_allThreeConfig_iff pos, mem_attractingBasin_allThreeConfig_iff]
  have hx0 : shift pos x (0, 0) = 3 := by
    have heq : pos + (0, 0) = (pos.1 + 0, pos.2 + 0) := Prod.ext rfl rfl
    simpa [shift_apply, heq] using mem_z2RectCylinder_iff.mp hx 0 0
  have hx1 : shift pos x (1, 0) = 3 := by
    have heq : pos + (1, 0) = (pos.1 + 1, pos.2 + 0) := Prod.ext rfl rfl
    simpa [shift_apply, heq] using mem_z2RectCylinder_iff.mp hx 1 0
  intro p
  let n : ℕ := max p.1.natAbs p.2.natAbs
  have hp_box := mem_z2Box_iff.mp (mem_z2Box_iff_max_natAbs.mpr (le_refl n) : p ∈ z2Box n)
  rw [abs_le, abs_le] at hp_box
  exact ⟨1 + 2 * n, languageShiftCA_two_two_iterate_odd_eq_three hx0 hx1 n p
    (by omega) (by omega) (by omega) (by omega)⟩

/-- At `(Pz, Pe) = (2, 2)`, every vertical domino cylinder `z2RectCylinder pos patThreeVert2` is
contained in `attractingBasin (languageShiftCA 2 2) allThreeConfig`. -/
theorem z2RectCylinder_patThreeVert2_subset_attractingBasin_two_two (pos : ℤ × ℤ) :
    z2RectCylinder pos patThreeVert2 ⊆ attractingBasin (languageShiftCA 2 2) allThreeConfig :=
  fun x hx ↦ (transposeZ2Config_mem_attractingBasin_allThreeConfig_iff x).mp
    (z2RectCylinder_patThreeHoriz2_subset_attractingBasin_two_two (pos.2, pos.1)
      ((transposeZ2Config_mem_z2RectCylinder_iff (pos.2, pos.1) patThreeHoriz2 x).mpr hx))

private def unitSignStep (z : ℤ) : ℤ := if 0 < z then -1 else 1

private lemma abs_unitSignStep_le_one (z : ℤ) : |unitSignStep z| ≤ 1 := by
  dsimp [unitSignStep]; split_ifs <;> simp

private lemma unitSignStep_ne_zero (z : ℤ) : unitSignStep z ≠ 0 := by
  dsimp [unitSignStep]; split_ifs <;> simp

private lemma abs_add_unitSignStep_le {R : ℕ} (hR : 1 ≤ R) {z : ℤ} (hz : |z| ≤ (R : ℤ) + 1) :
    |z + unitSignStep z| ≤ (R : ℤ) := by
  dsimp [unitSignStep]; rw [abs_le] at hz ⊢; split_ifs <;> omega

private lemma languageShiftCA_three_three_corner_step {y : (ℤ × ℤ) → Fin 4} {p : ℤ × ℤ}
    (h₁ : y (p + (unitSignStep p.1, 0)) = 3)
    (h₂ : y (p + (unitSignStep p.1, unitSignStep p.2)) = 3)
    (h₃ : y (p + (0, unitSignStep p.2)) = 3) : languageShiftCA 3 3 y p = 3 :=
  languageShiftCA_three_three_eq_three_of_three_neighbors
    (mem_z2Box_iff.mpr ⟨abs_unitSignStep_le_one p.1, by simp⟩)
    (mem_z2Box_iff.mpr ⟨abs_unitSignStep_le_one p.1, abs_unitSignStep_le_one p.2⟩)
    (mem_z2Box_iff.mpr ⟨by simp, abs_unitSignStep_le_one p.2⟩)
    (fun h ↦ unitSignStep_ne_zero p.2 (Prod.mk.inj h).2.symm)
    (fun h ↦ unitSignStep_ne_zero p.1 (Prod.mk.inj h).1)
    (fun h ↦ unitSignStep_ne_zero p.1 (Prod.mk.inj h).1) h₁ h₂ h₃

private lemma languageShiftCA_three_three_two_steps_z2Box_one {x : (ℤ × ℤ) → Fin 4}
    (hxm1 : x (-1, 0) = 3) (hx0 : x (0, 0) = 3) (hx1 : x (1, 0) = 3) :
    ∀ p ∈ z2Box 1, (languageShiftCA 3 3)^[2] x p = 3 := by
  let x₁ := languageShiftCA 3 3 x
  have hx₁_row : ∀ i : ℤ, |i| ≤ 1 → x₁ (i, 0) = 3 := fun i hi ↦ by
    rw [abs_le] at hi
    rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl | rfl | rfl
    · exact languageShiftCA_apply_of_eq_three 3 3 hxm1
    · exact languageShiftCA_apply_of_eq_three 3 3 hx0
    · exact languageShiftCA_apply_of_eq_three 3 3 hx1
  have hx₁_up : x₁ (0, 1) = 3 := languageShiftCA_three_three_eq_three_of_three_neighbors
    (u₁ := (-1, -1)) (u₂ := (0, -1)) (u₃ := (1, -1))
    (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    (by simpa using hxm1) (by simpa using hx0) (by simpa using hx1)
  have hx₁_dn : x₁ (0, -1) = 3 := languageShiftCA_three_three_eq_three_of_three_neighbors
    (u₁ := (-1, 1)) (u₂ := (0, 1)) (u₃ := (1, 1))
    (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    (by simpa using hxm1) (by simpa using hx0) (by simpa using hx1)
  have hx₁_col : ∀ j : ℤ, |j| ≤ 1 → x₁ (0, j) = 3 := fun j hj ↦ by
    rw [abs_le] at hj
    rcases (show j = -1 ∨ j = 0 ∨ j = 1 by omega) with rfl | rfl | rfl
    · exact hx₁_dn
    · exact hx₁_row 0 (by simp)
    · exact hx₁_up
  intro p hp; obtain ⟨hp1, hp2⟩ := mem_z2Box_iff.mp hp; rw [Nat.cast_one] at hp1 hp2
  change languageShiftCA 3 3 x₁ p = 3
  by_cases hp10 : p.1 = 0
  · rw [show p = (0, p.2) from Prod.ext hp10 rfl]
    exact languageShiftCA_apply_of_eq_three 3 3 (hx₁_col p.2 hp2)
  · by_cases hp20 : p.2 = 0
    · rw [show p = (p.1, 0) from Prod.ext rfl hp20]
      exact languageShiftCA_apply_of_eq_three 3 3 (hx₁_row p.1 hp1)
    · have h_u1 : p + (-p.1, -p.2) = (0, 0) := Prod.ext (by simp) (by simp)
      have h_u2 : p + (0, -p.2) = (p.1, 0) := Prod.ext (by simp) (by simp)
      have h_u3 : p + (-p.1, 0) = (0, p.2) := Prod.ext (by simp) (by simp)
      exact languageShiftCA_three_three_eq_three_of_three_neighbors
        (u₁ := (-p.1, -p.2)) (u₂ := (0, -p.2)) (u₃ := (-p.1, 0))
        (mem_z2Box_iff.mpr ⟨by simpa using hp1, by simpa using hp2⟩)
        (mem_z2Box_iff.mpr ⟨by simp, by simpa using hp2⟩)
        (mem_z2Box_iff.mpr ⟨by simpa using hp1, by simp⟩)
        (fun h ↦ hp10 (by have := (Prod.mk.inj h).1; omega))
        (fun h ↦ hp20 (by have := (Prod.mk.inj h).2; omega))
        (fun h ↦ hp10 (by have := (Prod.mk.inj h).1; omega))
        (by rw [h_u1]; exact hx₁_row 0 (by simp))
        (by rw [h_u2]; exact hx₁_row p.1 hp1) (by rw [h_u3]; exact hx₁_col p.2 hp2)

private lemma languageShiftCA_three_three_step1_horiz {R : ℕ} (hR : 1 ≤ R)
    {y : (ℤ × ℤ) → Fin 4} (hy : ∀ q ∈ z2Box R, y q = 3)
    {p : ℤ × ℤ} (hp1 : |p.1| ≤ (R : ℤ) + 1) (hp2 : |p.2| ≤ (R : ℤ) - 1) :
    languageShiftCA 3 3 y p = 3 := by
  have hdx := abs_unitSignStep_le_one p.1
  have hpx := abs_add_unitSignStep_le hR hp1
  rw [abs_le] at hp2
  exact languageShiftCA_three_three_eq_three_of_three_neighbors
    (u₁ := (unitSignStep p.1, -1)) (u₂ := (unitSignStep p.1, 0)) (u₃ := (unitSignStep p.1, 1))
    (mem_z2Box_iff.mpr ⟨hdx, by simp⟩) (mem_z2Box_iff.mpr ⟨hdx, by simp⟩)
    (mem_z2Box_iff.mpr ⟨hdx, by simp⟩)
    (fun h ↦ by have := (Prod.mk.inj h).2; omega)
    (fun h ↦ by have := (Prod.mk.inj h).2; omega)
    (fun h ↦ by have := (Prod.mk.inj h).2; omega)
    (hy _ (mem_z2Box_iff.mpr ⟨hpx, by rw [abs_le]; dsimp; omega⟩))
    (hy _ (mem_z2Box_iff.mpr ⟨hpx, by rw [abs_le]; dsimp; omega⟩))
    (hy _ (mem_z2Box_iff.mpr ⟨hpx, by rw [abs_le]; dsimp; omega⟩))

private lemma languageShiftCA_three_three_step2_horiz {R : ℕ} (hR : 1 ≤ R)
    {y : (ℤ × ℤ) → Fin 4} (hy : ∀ q ∈ z2Box R, y q = 3)
    {p : ℤ × ℤ} (hp1 : |p.1| ≤ (R : ℤ) + 1) (hp2 : |p.2| ≤ (R : ℤ)) :
    (languageShiftCA 3 3)^[2] y p = 3 := by
  change languageShiftCA 3 3 (languageShiftCA 3 3 y) p = 3
  by_cases hp1R : |p.1| ≤ (R : ℤ)
  · exact languageShiftCA_apply_of_eq_three 3 3
      (languageShiftCA_apply_of_eq_three 3 3 (hy p (mem_z2Box_iff.mpr ⟨hp1R, hp2⟩)))
  · by_cases hp2R : |p.2| ≤ (R : ℤ) - 1
    · exact languageShiftCA_apply_of_eq_three 3 3
        (languageShiftCA_three_three_step1_horiz hR hy hp1 hp2R)
    · have hpx := abs_add_unitSignStep_le hR hp1
      have hpy : |p.2 + unitSignStep p.2| ≤ (R : ℤ) - 1 := by
        dsimp [unitSignStep]; have hp2_lt := lt_abs.mp (not_le.mp hp2R)
        rw [abs_le] at hp2 ⊢; split_ifs <;> omega
      exact languageShiftCA_three_three_corner_step
        (languageShiftCA_apply_of_eq_three 3 3
          (hy _ (mem_z2Box_iff.mpr ⟨hpx, by simpa using hp2⟩)))
        (languageShiftCA_apply_of_eq_three 3 3
          (hy _ (mem_z2Box_iff.mpr ⟨hpx, hpy.trans (by omega)⟩)))
        (languageShiftCA_three_three_step1_horiz hR hy (by simpa using hp1) hpy)

private lemma languageShiftCA_three_three_three_steps_z2Box {R : ℕ} (hR : 1 ≤ R)
    {y : (ℤ × ℤ) → Fin 4} (hy : ∀ q ∈ z2Box R, y q = 3) :
    ∀ p ∈ z2Box (R + 1), (languageShiftCA 3 3)^[3] y p = 3 := by
  let y₂ := (languageShiftCA 3 3)^[2] y
  have hy₂_horiz : ∀ q : ℤ × ℤ, |q.1| ≤ (R : ℤ) + 1 → |q.2| ≤ (R : ℤ) → y₂ q = 3 :=
    fun q hq1 hq2 ↦ languageShiftCA_three_three_step2_horiz hR hy hq1 hq2
  have hy₂_vert : ∀ q : ℤ × ℤ, |q.1| ≤ (R : ℤ) → |q.2| ≤ (R : ℤ) + 1 → y₂ q = 3 :=
    fun q hq1 hq2 ↦ by
      have h := languageShiftCA_three_three_step2_horiz hR (y := transposeZ2Config y)
        (fun r hr ↦ hy (r.2, r.1) (mem_z2Box_iff.mpr ⟨(mem_z2Box_iff.mp hr).2,
          (mem_z2Box_iff.mp hr).1⟩)) (p := (q.2, q.1)) hq2 hq1
      rwa [languageShiftCA_iterate_transposeZ2Config, transposeZ2Config_apply] at h
  intro p hp; obtain ⟨hp1, hp2⟩ := mem_z2Box_iff.mp hp
  rw [Nat.cast_add, Nat.cast_one] at hp1 hp2
  rw [Function.iterate_succ_apply' (languageShiftCA 3 3) 2 y]
  change languageShiftCA 3 3 y₂ p = 3
  by_cases hp1R : |p.1| ≤ (R : ℤ)
  · exact languageShiftCA_apply_of_eq_three 3 3 (hy₂_vert p hp1R hp2)
  · by_cases hp2R : |p.2| ≤ (R : ℤ)
    · exact languageShiftCA_apply_of_eq_three 3 3 (hy₂_horiz p hp1 hp2R)
    · have hpx := abs_add_unitSignStep_le hR hp1
      have hpy := abs_add_unitSignStep_le hR hp2
      exact languageShiftCA_three_three_corner_step
        (hy₂_vert _ hpx (by simpa using hp2))
        (hy₂_vert _ hpx (hpy.trans (by omega)))
        (hy₂_horiz _ (by simpa using hp1) hpy)

private lemma languageShiftCA_three_three_iterate_eq_three_on_z2Box {x : (ℤ × ℤ) → Fin 4}
    (hxm1 : x (-1, 0) = 3) (hx0 : x (0, 0) = 3) (hx1 : x (1, 0) = 3) (n : ℕ) :
    ∀ p ∈ z2Box (n + 1), (languageShiftCA 3 3)^[2 + 3 * n] x p = 3 := by
  induction n with
  | zero => simpa using languageShiftCA_three_three_two_steps_z2Box_one hxm1 hx0 hx1
  | succ n ih =>
    rw [show 2 + 3 * (n + 1) = 3 + (2 + 3 * n) by omega, Function.iterate_add_apply]
    exact languageShiftCA_three_three_three_steps_z2Box (Nat.succ_pos n) ih

/-- Five-step `5 × 5` box checkpoint at `(Pz, Pe) = (3, 3)`: any configuration with `x (-1, 0) = 3`,
`x (0, 0) = 3`, and `x (1, 0) = 3` reaches state `3` across all of `z2Box 2 = [-2, 2] × [-2, 2]`
after `5` iterations of `languageShiftCA 3 3`. -/
theorem languageShiftCA_three_three_iterate_five_eq_three {x : (ℤ × ℤ) → Fin 4}
    (hxm1 : x (-1, 0) = 3) (hx0 : x (0, 0) = 3) (hx1 : x (1, 0) = 3) :
    ∀ p ∈ z2Box 2, (languageShiftCA 3 3)^[5] x p = 3 :=
  languageShiftCA_three_three_iterate_eq_three_on_z2Box hxm1 hx0 hx1 1

/-- At `(Pz, Pe) = (3, 3)`, every horizontal tromino cylinder `z2RectCylinder pos patThreeHoriz3`
is contained in `attractingBasin (languageShiftCA 3 3) allThreeConfig`. -/
theorem z2RectCylinder_patThreeHoriz3_subset_attractingBasin_three_three (pos : ℤ × ℤ) :
    z2RectCylinder pos patThreeHoriz3 ⊆ attractingBasin (languageShiftCA 3 3) allThreeConfig := by
  intro x hx
  rw [← shift_mem_attractingBasin_allThreeConfig_iff (pos + (1, 0)),
    mem_attractingBasin_allThreeConfig_iff]
  have hshift_mem : shift (pos + (1, 0)) x ∈ z2RectCylinder (-1, 0) patThreeHoriz3 := by
    rw [shift_mem_z2RectCylinder_iff]
    rwa [show pos + (1, 0) + (-1, 0) = pos from Prod.ext (by dsimp; omega) (by dsimp; omega)]
  have hxm1 : shift (pos + (1, 0)) x (-1, 0) = 3 :=
    by simpa using mem_z2RectCylinder_iff.mp hshift_mem 0 0
  have hx0 : shift (pos + (1, 0)) x (0, 0) = 3 :=
    by simpa using mem_z2RectCylinder_iff.mp hshift_mem 1 0
  have hx1 : shift (pos + (1, 0)) x (1, 0) = 3 :=
    by simpa using mem_z2RectCylinder_iff.mp hshift_mem 2 0
  exact fun p ↦ ⟨2 + 3 * max p.1.natAbs p.2.natAbs,
    languageShiftCA_three_three_iterate_eq_three_on_z2Box hxm1 hx0 hx1 _ p
      (mem_z2Box_iff_max_natAbs.mpr (Nat.le_succ _))⟩

/-- At `(Pz, Pe) = (3, 3)`, every vertical tromino cylinder `z2RectCylinder pos patThreeVert3` is
contained in `attractingBasin (languageShiftCA 3 3) allThreeConfig`. -/
theorem z2RectCylinder_patThreeVert3_subset_attractingBasin_three_three (pos : ℤ × ℤ) :
    z2RectCylinder pos patThreeVert3 ⊆ attractingBasin (languageShiftCA 3 3) allThreeConfig :=
  fun x hx ↦ (transposeZ2Config_mem_attractingBasin_allThreeConfig_iff x).mp
    (z2RectCylinder_patThreeHoriz3_subset_attractingBasin_three_three (pos.2, pos.1)
      ((transposeZ2Config_mem_z2RectCylinder_iff (pos.2, pos.1) patThreeHoriz3 x).mpr hx))

/-- Combined domino and tromino cylinder inclusions into the attracting basin of `allThreeConfig`:
`[33]` and `[3; 3]` lie in `attractingBasin (languageShiftCA 2 2) allThreeConfig`, and `[333]` and
`[3; 3; 3]` lie in `attractingBasin (languageShiftCA 3 3) allThreeConfig`. -/
theorem cylinders_subset_attractingBasin_two_two_and_three_three (pos : ℤ × ℤ) :
    z2RectCylinder pos patThreeHoriz2 ⊆ attractingBasin (languageShiftCA 2 2) allThreeConfig ∧
      z2RectCylinder pos patThreeVert2 ⊆ attractingBasin (languageShiftCA 2 2) allThreeConfig ∧
      z2RectCylinder pos patThreeHoriz3 ⊆ attractingBasin (languageShiftCA 3 3) allThreeConfig ∧
      z2RectCylinder pos patThreeVert3 ⊆ attractingBasin (languageShiftCA 3 3) allThreeConfig :=
  ⟨z2RectCylinder_patThreeHoriz2_subset_attractingBasin_two_two pos,
   z2RectCylinder_patThreeVert2_subset_attractingBasin_two_two pos,
   z2RectCylinder_patThreeHoriz3_subset_attractingBasin_three_three pos,
   z2RectCylinder_patThreeVert3_subset_attractingBasin_three_three pos⟩

/-- Sharp parameter classification of cylinder containment in the attracting basin of
`allThreeConfig`: `attractingBasin (languageShiftCA Pz Pe) allThreeConfig` contains a symbolic
cylinder `cylinder U z` if and only if `Pz ≤ 3 ∧ Pe ≤ 3`. -/
theorem exists_cylinder_subset_attractingBasin_allThreeConfig_iff {Pz Pe : ℕ} :
    (∃ (U : Finset (ℤ × ℤ)) (z : (ℤ × ℤ) → Fin 4),
      cylinder U z ⊆ attractingBasin (languageShiftCA Pz Pe) allThreeConfig) ↔
      Pz ≤ 3 ∧ Pe ≤ 3 := by
  refine ⟨fun ⟨U, z, hUz⟩ ↦ ?_, fun ⟨hPz, hPe⟩ ↦ ?_⟩
  · by_contra hnot
    exact not_cylinder_subset_attractingBasin_allThreeConfig_of_four_le (by omega) U z hUz
  · obtain ⟨z, hz⟩ := exists_cylinder_eq_z2RectCylinder (0, 0) patThreeHoriz3
    exact ⟨z2RectSupport (0, 0) 3 1, z, fun x hx ↦
      mem_attractingBasin_allThreeConfig_of_le hPz hPe (LangBitwiseLe.refl x)
        (z2RectCylinder_patThreeHoriz3_subset_attractingBasin_three_three (0, 0) (hz.symm ▸ hx))⟩

/-- Sharp parameter classification of rectangular-cylinder exclusion from the attracting basin of
`allThreeConfig`: no rectangular cylinder `z2RectCylinder pos w` lies in
`attractingBasin (languageShiftCA Pz Pe) allThreeConfig` if and only if `4 ≤ Pz ∨ 4 ≤ Pe`. -/
theorem forall_not_z2RectCylinder_subset_attractingBasin_allThreeConfig_iff {Pz Pe : ℕ} :
    (∀ (pos : ℤ × ℤ) (n m : ℕ) (w : Fin n × Fin m → Fin 4),
      ¬ z2RectCylinder pos w ⊆ attractingBasin (languageShiftCA Pz Pe) allThreeConfig) ↔
      4 ≤ Pz ∨ 4 ≤ Pe := by
  refine ⟨fun hall ↦ ?_, fun h4 pos _n _m w ↦
    not_z2RectCylinder_subset_attractingBasin_allThreeConfig_of_four_le h4 pos w⟩
  by_contra hnot
  exact hall (0, 0) 3 1 patThreeHoriz3 fun x hx ↦
    mem_attractingBasin_allThreeConfig_of_le (by omega) (by omega) (LangBitwiseLe.refl x)
      (z2RectCylinder_patThreeHoriz3_subset_attractingBasin_three_three (0, 0) hx)

/-- Sharp parameter classification of when the attracting basin of `allThreeConfig` has nonempty
interior in `(ℤ × ℤ) → Fin 4`: the interior is nonempty if and only if `Pz ≤ 3 ∧ Pe ≤ 3`. -/
theorem nonempty_interior_attractingBasin_allThreeConfig_iff {Pz Pe : ℕ} :
    (interior (attractingBasin (languageShiftCA Pz Pe) allThreeConfig)).Nonempty ↔
      Pz ≤ 3 ∧ Pe ≤ 3 :=
  nonempty_interior_iff_exists_cylinder_subset.trans
    exists_cylinder_subset_attractingBasin_allThreeConfig_iff

end Papers.arxiv_2304_01229
