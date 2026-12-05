module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03163.BinaryExpSpaces
public import Papers.arxiv_2305_03163.DihedralDouble
public import Papers.arxiv_2305_03163.RainbowDuplicate

import Mathlib.Tactic.FinCases

/-!
# Rainbow Duplicate Examples: Dihedral Doubles and Boolean Discrete Spaces

Formalizes the rainbow-duplicate realizations and admissibility examples from Section 5 of
Christian Bargetz, Adam Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free
spaces* (`arXiv:2305.03163`, `main.tex`, lines 1410–1451) under
standard Lean axioms.

## Main declarations

- Dihedral doubles as rainbow duplicates:
  `CycleSpace.rotSubgroup`, `CycleSpace.mem_rotSubgroup`, `CycleSpace.rotSubgroup_unique`,
  `DihedralDoubleSpace.rainbowR`, `DihedralDoubleSpace.isometryEquiv_rainbowDuplicate`.
- Admissible subgroups and Boolean rainbow duplicate example: `isAdmissible_of_isBooleanGroup`,
  `exists_rainbowDuplicate_dist_of_finite`, `DiscreteBinExp`, `DiscreteBinExp.equivBinExp`,
  `DiscreteBinExp.toBinExp_zero`, `DiscreteBinExp.toBinExp_add`, `DiscreteBinExp.toBinExp_neg`,
  `DiscreteBinExp.toBinExp_sub`, `DiscreteBinExp.card`, `DiscreteBinExp.dist_eq`,
  `DiscreteBinExp.transIso`, `DiscreteBinExp.transIso_apply`,
  `DiscreteBinExp.translationSubgroup`, `DiscreteBinExp.translationSubgroup_unique`,
  `DiscreteBinExp.translationSubgroup_isBooleanGroup`, `DiscreteBinExp.binExpAutMulEquiv`,
  `BooleanRainbowSpace`, `DiscreteBinExp.rainbow_tri`, `booleanRainbowMetricSpace`,
  `booleanRainbowSpace_isBooleanMetricSpace`, `booleanRainbowSpace_not_isIsoscelesFree`,
  `booleanRainbowSpace_example`.

## Source correspondence

- `\label{g-is-reflection}` (`main.tex` lines 1410–1412): `CycleSpace.rotSubgroup`,
  `CycleSpace.rotSubgroup_unique`, `DihedralDoubleSpace.rainbowR`,
  `DihedralDoubleSpace.isometryEquiv_rainbowDuplicate`.
- `\label{admissible-map-exists}` (`main.tex` lines 1441–1446): `isAdmissible_of_isBooleanGroup`,
  `exists_rainbowDuplicate_dist_of_finite`.
- `\label{ex:boolean_rainbow}` (`main.tex` lines 1448–1451): `DiscreteBinExp`,
  `DiscreteBinExp.translationSubgroup`, `DiscreteBinExp.binExpAutMulEquiv`,
  `BooleanRainbowSpace`, `booleanRainbowMetricSpace`, `booleanRainbowSpace_isBooleanMetricSpace`,
  `booleanRainbowSpace_not_isIsoscelesFree`, `booleanRainbowSpace_example`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Dihedral doubles as rainbow duplicates -/

section DihedralDoubleRainbow

/-- The subgroup of rotations on `CycleSpace n`. -/
noncomputable def CycleSpace.rotSubgroup (n : ℕ) [NeZero n] :
    Subgroup (CycleSpace n ≃ᵢ CycleSpace n) where
  carrier := Set.range (CycleSpace.rot (n := n))
  one_mem' := ⟨0, IsometryEquiv.ext fun i ↦ CycleSpace.ext (add_zero i.val)⟩
  mul_mem' := by rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩; exact ⟨k₁ + k₂, IsometryEquiv.ext fun i ↦
    CycleSpace.ext (by simp only [IsometryEquiv.mul_apply, CycleSpace.rot_apply]; abel)⟩
  inv_mem' := by rintro _ ⟨k, rfl⟩; exact ⟨-k, IsometryEquiv.ext fun i ↦
    CycleSpace.ext (by simp only [CycleSpace.rot_apply]; exact (sub_eq_add_neg i.val k).symm)⟩

/-- Membership characterization for `CycleSpace.rotSubgroup`. -/
theorem CycleSpace.mem_rotSubgroup {n : ℕ} [NeZero n] (f : CycleSpace n ≃ᵢ CycleSpace n) :
    f ∈ CycleSpace.rotSubgroup n ↔ ∃ k : Fin n, f = CycleSpace.rot k := by
  change f ∈ Set.range (CycleSpace.rot (n := n)) ↔ _
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

private lemma CycleSpace.rot_eq_of_mem_rotSubgroup {n : ℕ} [NeZero n]
    (h : CycleSpace.rotSubgroup n) : h.1 = CycleSpace.rot (h.1 ⟨0⟩).val := by
  obtain ⟨k, hk⟩ := h.2; rw [show (h.1 ⟨0⟩).val = k by rw [← hk]; exact zero_add k, hk]

/-- The rotation subgroup acts simply transitively on `CycleSpace n`. -/
theorem CycleSpace.rotSubgroup_unique (n : ℕ) [NeZero n] :
    ∀ x y : CycleSpace n, ∃! h : CycleSpace.rotSubgroup n, h.1 x = y := fun x y ↦ by
  refine ⟨⟨CycleSpace.rot (y.val - x.val), ⟨y.val - x.val, rfl⟩⟩,
    CycleSpace.ext (by simp [CycleSpace.rot_apply]), fun h hh ↦ ?_⟩
  obtain ⟨k, hk⟩ := h.2
  have hk_eq : k = y.val - x.val :=
    eq_sub_of_add_eq' (by simpa [← hk, CycleSpace.rot_apply] using congrArg CycleSpace.val hh)
  exact Subtype.ext (hk.symm.trans (congrArg CycleSpace.rot hk_eq))

/-- Inter-copy distance map `r` on `CycleSpace.rotSubgroup n` induced by `q : Fin n → ℝ`. -/
noncomputable def DihedralDoubleSpace.rainbowR {n : ℕ} [NeZero n] (q : Fin n → ℝ)
    (h : CycleSpace.rotSubgroup n) : ℝ := q (h.1 ⟨0⟩).val

private lemma dihedralDouble_rainbowR_shift {n : ℕ} [NeZero n] (q : Fin n → ℝ)
    (x y : CycleSpace n) :
    DihedralDoubleSpace.rainbowR q
        (uniqueShift (CycleSpace.rotSubgroup n) (CycleSpace.rotSubgroup_unique n) x y) =
      q (y.val - x.val) := by
  have hsh : uniqueShift (CycleSpace.rotSubgroup n) (CycleSpace.rotSubgroup_unique n) x y =
      ⟨CycleSpace.rot (y.val - x.val), ⟨y.val - x.val, rfl⟩⟩ :=
    uniqueShift_eq _ _ (CycleSpace.ext (by simp [CycleSpace.rot_apply]))
  rw [hsh]; dsimp only [DihedralDoubleSpace.rainbowR]; rw [CycleSpace.rot_apply, zero_add]

private lemma cycleSpace_dist_bounds {n : ℕ} [NeZero n] :
    (∀ x y : CycleSpace n, x ≠ y → (1 : ℝ) ≤ dist x y) ∧
      (∀ x y : CycleSpace n, dist x y ≤ ((n / 2 : ℕ) : ℝ)) :=
  ⟨fun x y hxy ↦ cycleSpace_one_le_dist_of_ne (i := x.val) (j := y.val)
      fun h ↦ hxy (CycleSpace.ext h),
    fun x y ↦ cycleSpace_dist_le_half x.val y.val⟩

/-- Every `DihedralDoubleSpace n` ($n \ge 1$) with injective `q` is isometric to a rainbow
duplicate of `CycleSpace n` via `CycleSpace.rotSubgroup n` and `CycleSpace.refl 0`. -/
theorem DihedralDoubleSpace.isometryEquiv_rainbowDuplicate {n : ℕ} [NeZero n] (q : Fin n → ℝ)
    (hq_gt : ∀ k : Fin n, ((n / 2 : ℕ) : ℝ) < q k)
    (hq_sub : ∀ i j : Fin n, |q i - q j| ≤ 1) (hq_inj : Function.Injective q) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    ∃ r : CycleSpace.rotSubgroup n → ℝ, ∃ hr_pos : ∀ h, 0 < r h,
      ∃ hr_tri : ∀ a b c : RainbowDuplicate (CycleSpace n),
        RainbowDuplicate.distFun (CycleSpace.rotSubgroup_unique n) r a c ≤
          RainbowDuplicate.distFun (CycleSpace.rotSubgroup_unique n) r a b +
            RainbowDuplicate.distFun (CycleSpace.rotSubgroup_unique n) r b c,
      (∀ h, r h ∉ distSet (CycleSpace n)) ∧ Function.Injective r ∧
        (∀ a b : CycleSpace.rotSubgroup n, a * b = b * a) ∧
        CycleSpace.refl (0 : Fin n) * CycleSpace.refl 0 = 1 ∧
        (∀ h : CycleSpace.rotSubgroup n,
          CycleSpace.refl (0 : Fin n) * h.1 * (CycleSpace.refl 0)⁻¹ = (h⁻¹).1) ∧
        let _ := rainbowDuplicateMetricSpace (CycleSpace.rotSubgroup_unique n) r hr_pos hr_tri
        Nonempty (DihedralDoubleSpace n ≃ᵢ RainbowDuplicate (CycleSpace n)) := by
  dsimp only; let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  let r := DihedralDoubleSpace.rainbowR q
  have hr_pos : ∀ h : CycleSpace.rotSubgroup n, 0 < r h :=
    fun _ ↦ lt_of_le_of_lt (Nat.cast_nonneg _) (hq_gt _)
  have hr_tri : ∀ a b c : RainbowDuplicate (CycleSpace n),
      RainbowDuplicate.distFun (CycleSpace.rotSubgroup_unique n) r a c ≤
        RainbowDuplicate.distFun (CycleSpace.rotSubgroup_unique n) r a b +
          RainbowDuplicate.distFun (CycleSpace.rotSubgroup_unique n) r b c :=
    rainbowDuplicate_triangle_of_bounds (CycleSpace.rotSubgroup_unique n) r
      cycleSpace_dist_bounds.1 cycleSpace_dist_bounds.2 (fun _ _ _ ↦ hq_sub _ _)
      (fun _ ↦ (hq_gt _).le)
  let _ := rainbowDuplicateMetricSpace (CycleSpace.rotSubgroup_unique n) r hr_pos hr_tri
  refine ⟨r, hr_pos, hr_tri, fun h hd ↦ ?_, fun h₁ h₂ heq ↦ Subtype.ext ?_,
    fun ⟨_, k₁, rfl⟩ ⟨_, k₂, rfl⟩ ↦ Subtype.ext ?_, ?_, fun ⟨_, k, rfl⟩ ↦ ?_, ⟨{
      toFun := fun p ↦ ⟨⟨p.i⟩, p.b⟩, invFun := fun q' ↦ ⟨q'.pt.val, q'.copy⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun ⟨ip, bp⟩ ⟨is, bs⟩ ↦ by
        rw [RainbowDuplicate.dist_eq, DihedralDoubleSpace.dist_eq]
        rcases fin2_cases bp with rfl | rfl <;> rcases fin2_cases bs with rfl | rfl
        · simp [RainbowDuplicate.distFun_same, DihedralDoubleSpace.distFun_same]
        · rw [RainbowDuplicate.distFun_zero_one, DihedralDoubleSpace.distFun_zero_one]
          exact dihedralDouble_rainbowR_shift q _ _
        · rw [RainbowDuplicate.distFun_one_zero, DihedralDoubleSpace.distFun_one_zero]
          exact dihedralDouble_rainbowR_shift q _ _
        · simp [RainbowDuplicate.distFun_same, DihedralDoubleSpace.distFun_same] }⟩⟩
  · obtain ⟨x, y, hxy⟩ := mem_distSet.mp hd
    exact not_lt_of_ge (hxy ▸ cycleSpace_dist_bounds.2 x y) (hq_gt _)
  · exact (CycleSpace.rot_eq_of_mem_rotSubgroup h₁).trans
      ((congrArg CycleSpace.rot (hq_inj heq)).trans (CycleSpace.rot_eq_of_mem_rotSubgroup h₂).symm)
  · exact IsometryEquiv.ext fun i ↦ CycleSpace.ext (by
      simp only [Subgroup.coe_mul, IsometryEquiv.mul_apply, CycleSpace.rot_apply]; abel)
  · exact IsometryEquiv.ext fun i ↦ CycleSpace.ext (sub_sub_cancel 0 i.val)
  · exact IsometryEquiv.ext fun i ↦ CycleSpace.ext (by
      change (0 : Fin n) - ((0 - i.val) + k) = i.val - k; abel)

end DihedralDoubleRainbow

/-! ### Admissibility and Boolean rainbow duplicate example -/

section AdmissibleAndBooleanExample

/-- Every Boolean subgroup $H \le \mathrm{Aut}(X)$ is Abelian and admits an involution inverting
every element of $H$ by conjugation. -/
theorem isAdmissible_of_isBooleanGroup {X : Type*} [PseudoMetricSpace X]
    {H : Subgroup (X ≃ᵢ X)} (hB : IsBooleanGroup H) :
    (∀ a b : H, a * b = b * a) ∧
      (∀ g : H, g.1 * g.1 = 1 ∧ ∀ h : H, g.1 * h.1 * g.1⁻¹ = (h⁻¹).1) ∧
      ∃ g : X ≃ᵢ X, g * g = 1 ∧ ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1 := by
  refine ⟨fun a b ↦ hB.mul_comm a b, fun g ↦ ⟨congrArg Subtype.val (hB.mul_self_eq_one g),
    fun h ↦ ?_⟩, ⟨1, one_mul 1, fun h ↦ by simp [hB.inv_eq_self h]⟩⟩
  simpa using congrArg Subtype.val (show g * h * g⁻¹ = h⁻¹ by
    rw [hB.mul_comm g h, mul_assoc, mul_inv_cancel, mul_one, hB.inv_eq_self h])

/-- On any finite nonempty metric space `X` with a simply transitive `H ≤ Aut(X)`, there exists
an injective map `r : H → (0, ∞) \ distSet X` satisfying the rainbow triangle inequality. -/
theorem exists_rainbowDuplicate_dist_of_finite {X : Type*} [MetricSpace X] [Finite X] [Nonempty X]
    {H : Subgroup (X ≃ᵢ X)} (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y) :
    ∃ r : H → ℝ, (∀ h, 0 < r h) ∧
      (∀ a b c : RainbowDuplicate X,
        RainbowDuplicate.distFun h_uniq r a c ≤
          RainbowDuplicate.distFun h_uniq r a b + RainbowDuplicate.distFun h_uniq r b c) ∧
      (∀ h, r h ∉ distSet X) ∧ Function.Injective r := by
  classical
  have _ := Fintype.ofFinite X; obtain ⟨x₀⟩ := ‹Nonempty X›
  have _ : Finite H := Finite.of_injective (fun h : H ↦ h.1 x₀) fun _ _ heq ↦
    (uniqueShift_eq H h_uniq heq).symm.trans (uniqueShift_eq H h_uniq rfl)
  have _ := Fintype.ofFinite H
  let S : Finset ℝ := Finset.univ.image fun p : X × X ↦ dist p.1 p.2
  have hS_ne : S.Nonempty := ⟨dist x₀ x₀, Finset.mem_image.mpr ⟨(x₀, x₀), Finset.mem_univ _, rfl⟩⟩
  let M : ℝ := max 1 (S.max' hS_ne)
  have hM_ge : ∀ x y : X, dist x y ≤ M := fun x y ↦
    (Finset.le_max' S _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩)).trans
      (le_max_right _ _)
  obtain ⟨m, hm_pos, hm_le⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x y : X, x ≠ y → m ≤ dist x y := by
    rcases subsingleton_or_nontrivial X with hsub | _
    · exact ⟨1, zero_lt_one, fun x y hxy ↦ absurd (Subsingleton.elim x y) hxy⟩
    · obtain ⟨a, b, hab⟩ := exists_pair_ne X
      let T : Finset ℝ := (Finset.univ.filter fun p : X × X ↦ p.1 ≠ p.2).image fun p ↦
        dist p.1 p.2
      have hT_ne : T.Nonempty := ⟨dist a b, Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩⟩
      obtain ⟨p, hpP, hpm⟩ := Finset.mem_image.mp (Finset.min'_mem T hT_ne)
      exact ⟨T.min' hT_ne, hpm.symm ▸ dist_pos.mpr (Finset.mem_filter.mp hpP).2, fun x y hxy ↦
        Finset.min'_le T _ (Finset.mem_image.mpr
          ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩)⟩
  let e := Fintype.equivFin H; let K := Fintype.card H
  let r : H → ℝ := fun h ↦ M + 1 + ((e h : ℕ) : ℝ) / ((K : ℝ) + 1) * m
  have hr_ge : ∀ h : H, M + 1 ≤ r h := fun h ↦ by
    dsimp only [r]; linarith [show 0 ≤ ((e h : ℕ) : ℝ) / ((K : ℝ) + 1) * m by positivity]
  have hr_diff : ∀ h₁ h₂ : H, h₁ ≠ h₂ → |r h₁ - r h₂| ≤ m := fun h₁ h₂ _ ↦ by
    have hsub : r h₁ - r h₂ = (((e h₁ : ℕ) : ℝ) - ((e h₂ : ℕ) : ℝ)) / ((K : ℝ) + 1) * m := by
      dsimp only [r]; ring
    rw [hsub, abs_mul, abs_of_pos hm_pos, abs_div, abs_of_pos (by positivity : (0 : ℝ) < K + 1)]
    have h1 : ((e h₁ : ℕ) : ℝ) < K := Nat.cast_lt.mpr (e h₁).isLt
    have h2 : ((e h₂ : ℕ) : ℝ) < K := Nat.cast_lt.mpr (e h₂).isLt
    have habs : |((e h₁ : ℕ) : ℝ) - ((e h₂ : ℕ) : ℝ)| ≤ (K : ℝ) + 1 := by
      rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (e h₁ : ℕ) from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ (e h₂ : ℕ) from Nat.cast_nonneg _]
    calc (|((e h₁ : ℕ) : ℝ) - ((e h₂ : ℕ) : ℝ)| / ((K : ℝ) + 1)) * m
        ≤ 1 * m := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr habs) hm_pos.le
      _ = m := one_mul m
  exact ⟨r,
    fun h ↦ by linarith [lt_of_lt_of_le zero_lt_one (le_max_left 1 (S.max' hS_ne)), hr_ge h],
    rainbowDuplicate_triangle_of_bounds h_uniq r hm_le hM_ge hr_diff fun h ↦ by linarith [hr_ge h],
    fun h hd ↦ by obtain ⟨x, y, hxy⟩ := mem_distSet.mp hd; linarith [hM_ge x y, hr_ge h],
    fun h₁ h₂ heq ↦ by
      dsimp only [r] at heq
      have he1 : ((e h₁ : ℕ) : ℝ) = ((e h₂ : ℕ) : ℝ) := (div_left_inj₀
        (by positivity : ((K : ℝ) + 1) ≠ 0)).mp (mul_right_cancel₀ hm_pos.ne' (by linarith))
      exact e.injective (Fin.ext (Nat.cast_injective he1))⟩

/-- Copy of `BinExpFinite n` with discrete metric $d(x, y) = 1$ for $x \neq y$. -/
@[ext]
structure DiscreteBinExp (n : ℕ) where
  /-- Underlying vector in `BinExpFinite n`. -/
  toBinExp : BinExpFinite n

/-- Canonical equivalence `DiscreteBinExp n ≃ BinExpFinite n`. -/
def DiscreteBinExp.equivBinExp (n : ℕ) : DiscreteBinExp n ≃ BinExpFinite n :=
  ⟨DiscreteBinExp.toBinExp, DiscreteBinExp.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Decidable equality on `DiscreteBinExp n`. -/
instance (n : ℕ) : DecidableEq (DiscreteBinExp n) := fun x y ↦ decidable_of_iff
  (BinExpFinite.equivFinset n x.toBinExp = BinExpFinite.equivFinset n y.toBinExp)
  ⟨fun h ↦ DiscreteBinExp.ext ((BinExpFinite.equivFinset n).injective h),
    fun h ↦ congrArg (BinExpFinite.equivFinset n) (congrArg DiscreteBinExp.toBinExp h)⟩

/-- Finite-type instance on `DiscreteBinExp n`. -/
instance (n : ℕ) : Fintype (DiscreteBinExp n) :=
  Fintype.ofEquiv (BinExpFinite n) (DiscreteBinExp.equivBinExp n).symm

/-- Additive commutative group structure on `DiscreteBinExp n`. -/
noncomputable instance (n : ℕ) : AddCommGroup (DiscreteBinExp n) :=
  (DiscreteBinExp.equivBinExp n).addCommGroup

@[simp, grind =]
theorem DiscreteBinExp.toBinExp_zero (n : ℕ) : (0 : DiscreteBinExp n).toBinExp = 0 := rfl

@[simp, grind =]
theorem DiscreteBinExp.toBinExp_add {n : ℕ} (x y : DiscreteBinExp n) :
    (x + y).toBinExp = x.toBinExp + y.toBinExp := rfl

@[simp, grind =]
theorem DiscreteBinExp.toBinExp_neg {n : ℕ} (x : DiscreteBinExp n) :
    (-x).toBinExp = -x.toBinExp := rfl

@[simp, grind =]
theorem DiscreteBinExp.toBinExp_sub {n : ℕ} (x y : DiscreteBinExp n) :
    (x - y).toBinExp = x.toBinExp - y.toBinExp := rfl

/-- Normed additive commutative group structure on `DiscreteBinExp n`. -/
noncomputable instance (n : ℕ) : NormedAddCommGroup (DiscreteBinExp n) :=
  (discreteAddGroupNorm (DiscreteBinExp n)).toNormedAddCommGroup

/-- Nonemptiness of `DiscreteBinExp n`. -/
instance (n : ℕ) : Nonempty (DiscreteBinExp n) := ⟨0⟩

@[simp, grind =]
theorem DiscreteBinExp.card (n : ℕ) : Fintype.card (DiscreteBinExp n) = 2 ^ n := by
  rw [Fintype.ofEquiv_card, BinExpFinite.card]

/-- Closed-form distance formula on `DiscreteBinExp n`. -/
theorem DiscreteBinExp.dist_eq {n : ℕ} (x y : DiscreteBinExp n) :
    dist x y = if x = y then 0 else 1 := by
  rw [dist_eq_norm]; change discreteAddGroupNorm (DiscreteBinExp n) (x - y) = _
  rw [discreteAddGroupNorm_apply]; by_cases hxy : x = y <;> simp [hxy, sub_eq_zero]

/-- Translation automorphism $x \mapsto x + c$ of `DiscreteBinExp n`. -/
noncomputable def DiscreteBinExp.transIso {n : ℕ} (c : DiscreteBinExp n) :
    DiscreteBinExp n ≃ᵢ DiscreteBinExp n where
  toEquiv := Equiv.addRight c
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change dist (x + c) (y + c) = dist x y
    rw [DiscreteBinExp.dist_eq, DiscreteBinExp.dist_eq, if_congr (add_left_inj c) rfl rfl]

@[simp, grind =]
theorem DiscreteBinExp.transIso_apply {n : ℕ} (c x : DiscreteBinExp n) :
    DiscreteBinExp.transIso c x = x + c := rfl

/-- The subgroup of translations of `DiscreteBinExp n`. -/
noncomputable def DiscreteBinExp.translationSubgroup (n : ℕ) :
    Subgroup (DiscreteBinExp n ≃ᵢ DiscreteBinExp n) where
  carrier := Set.range (DiscreteBinExp.transIso (n := n))
  one_mem' := ⟨0, IsometryEquiv.ext fun x ↦ by simp [add_zero]⟩
  mul_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, IsometryEquiv.ext fun x ↦ by
    simp only [IsometryEquiv.mul_apply, DiscreteBinExp.transIso_apply]; abel⟩
  inv_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, IsometryEquiv.ext fun x ↦ by
    change DiscreteBinExp.transIso (-c) x = (DiscreteBinExp.transIso c).symm x
    rw [eq_comm, IsometryEquiv.symm_apply_eq]; simp [neg_add_cancel_right]⟩

/-- `DiscreteBinExp.translationSubgroup n` acts simply transitively. -/
theorem DiscreteBinExp.translationSubgroup_unique (n : ℕ) :
    ∀ x y : DiscreteBinExp n, ∃! h : DiscreteBinExp.translationSubgroup n, h.1 x = y := fun x y ↦ by
  refine ⟨⟨DiscreteBinExp.transIso (y - x), ⟨y - x, rfl⟩⟩, by simp [sub_eq_add_neg], fun h hh ↦ ?_⟩
  obtain ⟨c, hc⟩ := h.2; have hx : x + c = y := by simpa [← hc] using hh
  exact Subtype.ext (hc.symm.trans (congrArg DiscreteBinExp.transIso (eq_sub_of_add_eq' hx)))

/-- `DiscreteBinExp.translationSubgroup n` is a Boolean group. -/
theorem DiscreteBinExp.translationSubgroup_isBooleanGroup (n : ℕ) :
    IsBooleanGroup (DiscreteBinExp.translationSubgroup n) := by
  rintro ⟨_, c, rfl⟩; ext x
  have hcc : c + c = 0 := DiscreteBinExp.ext (Z2NormedSpace.ext (FinsetVec.add_self _))
  simp [add_assoc, hcc]

/-- Group isomorphism `Aut(BinExpFinite n) ≃* DiscreteBinExp.translationSubgroup n`. -/
noncomputable def DiscreteBinExp.binExpAutMulEquiv (n : ℕ) :
    (BinExpFinite n ≃ᵢ BinExpFinite n) ≃* DiscreteBinExp.translationSubgroup n := by
  let hu := IsIsoscelesFree.isUniquelyHomogeneousOfDegree_one
    (Z2NormedSpace.isHomogeneousOfDegree_one (binExpNormFinite n))
  let toTrans : (BinExpFinite n ≃ᵢ BinExpFinite n) → DiscreteBinExp.translationSubgroup n :=
    fun f ↦ ⟨DiscreteBinExp.transIso ⟨f 0⟩, ⟨⟨f 0⟩, rfl⟩⟩
  have h_eq : ∀ f : BinExpFinite n ≃ᵢ BinExpFinite n, ∀ x : BinExpFinite n, f x = x + f 0 :=
    fun f x ↦ by
      let tf : BinExpFinite n ≃ᵢ BinExpFinite n :=
        { toEquiv := Equiv.addRight (f 0), isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
            simp [dist_eq_norm, add_sub_add_right_eq_sub] }
      obtain ⟨_, _, huniq⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp hu 0 (f 0)
      exact DFunLike.congr_fun ((huniq f rfl).trans (huniq tf (zero_add (f 0))).symm) x
  refine MulEquiv.ofBijective
    ({ toFun := toTrans
       map_one' := Subtype.ext (IsometryEquiv.ext fun x ↦ by
         change DiscreteBinExp.transIso ⟨(1 : BinExpFinite n ≃ᵢ BinExpFinite n) 0⟩ x = x
         rw [IsometryEquiv.coe_one, id_eq]; exact add_zero x)
       map_mul' := fun f g ↦ Subtype.ext (IsometryEquiv.ext fun x ↦ by
         change x + ⟨(f * g) 0⟩ = x + ⟨g 0⟩ + ⟨f 0⟩
         rw [show (⟨(f * g) 0⟩ : DiscreteBinExp n) = ⟨g 0⟩ + ⟨f 0⟩ from
           DiscreteBinExp.ext (h_eq f (g 0)), add_assoc]) } :
      (BinExpFinite n ≃ᵢ BinExpFinite n) →* DiscreteBinExp.translationSubgroup n)
    ⟨fun f₁ f₂ heq ↦ IsometryEquiv.ext fun x ↦ by
        have h0 : f₁ 0 = f₂ 0 := by
          simpa [toTrans] using congrArg
            (fun h : DiscreteBinExp.translationSubgroup n ↦ (h.1 0).toBinExp) heq
        rw [h_eq f₁ x, h_eq f₂ x, h0],
     fun ⟨_, c, rfl⟩ ↦ ⟨{ toEquiv := Equiv.addRight c.toBinExp, isometry_toFun :=
        Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm, add_sub_add_right_eq_sub] },
      Subtype.ext (IsometryEquiv.ext fun x ↦ by
        change x + ⟨(0 : BinExpFinite n) + c.toBinExp⟩ = x + c; rw [zero_add])⟩⟩

/-- The Boolean rainbow duplicate $Y_n \times_r 2$ over `DiscreteBinExp n`. -/
abbrev BooleanRainbowSpace (n : ℕ) : Type := RainbowDuplicate (DiscreteBinExp n)

/-- Triangle inequality for `BooleanRainbowSpace n` when `r` takes values in `(1, 2)`. -/
theorem DiscreteBinExp.rainbow_tri {n : ℕ} (r : DiscreteBinExp.translationSubgroup n → ℝ)
    (hr : ∀ h, 1 < r h ∧ r h < 2) (a b c : BooleanRainbowSpace n) :
    RainbowDuplicate.distFun (DiscreteBinExp.translationSubgroup_unique n) r a c ≤
      RainbowDuplicate.distFun (DiscreteBinExp.translationSubgroup_unique n) r a b +
        RainbowDuplicate.distFun (DiscreteBinExp.translationSubgroup_unique n) r b c :=
  rainbowDuplicate_triangle_of_bounds (DiscreteBinExp.translationSubgroup_unique n) r (m := 1)
    (M := 1) (fun x y hxy ↦ by rw [DiscreteBinExp.dist_eq]; simp [hxy])
    (fun x y ↦ by rw [DiscreteBinExp.dist_eq]; split_ifs <;> norm_num)
    (fun h₁ h₂ _ ↦ by
      rcases hr h₁ with ⟨_, _⟩; rcases hr h₂ with ⟨_, _⟩; rw [abs_le]; constructor <;> linarith)
    (fun h ↦ (hr h).1.le) a b c

/-- Metric space structure on `BooleanRainbowSpace n` for any `r : H → (1, 2)`. -/
@[instance_reducible]
noncomputable def booleanRainbowMetricSpace {n : ℕ}
    (r : DiscreteBinExp.translationSubgroup n → ℝ) (hr : ∀ h, 1 < r h ∧ r h < 2) :
    MetricSpace (BooleanRainbowSpace n) :=
  rainbowDuplicateMetricSpace (DiscreteBinExp.translationSubgroup_unique n) r
    (fun h ↦ lt_trans zero_lt_one (hr h).1) (DiscreteBinExp.rainbow_tri r hr)

/-- For every $n$ and injective $r : H \to (1, 2)$, `BooleanRainbowSpace n` is Boolean. -/
theorem booleanRainbowSpace_isBooleanMetricSpace {n : ℕ}
    (r : DiscreteBinExp.translationSubgroup n → ℝ) (hr : ∀ h, 1 < r h ∧ r h < 2)
    (hr_inj : Function.Injective r) :
    let _ := booleanRainbowMetricSpace r hr
    IsBooleanMetricSpace (BooleanRainbowSpace n) := by
  dsimp only; let _ := booleanRainbowMetricSpace r hr
  have hB := DiscreteBinExp.translationSubgroup_isBooleanGroup n
  obtain ⟨h_ab, _, g, hg_sq, hg_conj⟩ := isAdmissible_of_isBooleanGroup hB
  exact (RainbowDuplicate.isBooleanMetricSpace_iff (DiscreteBinExp.translationSubgroup_unique n) r
    (fun h ↦ lt_trans zero_lt_one (hr h).1) (DiscreteBinExp.rainbow_tri r hr) h_ab
    (fun h hd ↦ by
      obtain ⟨x, y, hxy⟩ := mem_distSet.mp hd
      rw [DiscreteBinExp.dist_eq] at hxy; split_ifs at hxy <;> linarith [(hr h).1])
    hr_inj g hg_sq hg_conj).mpr hB

/-- For $n \ge 2$, `BooleanRainbowSpace n` is not isosceles-free. -/
theorem booleanRainbowSpace_not_isIsoscelesFree {n : ℕ} (hn : 2 ≤ n)
    (r : DiscreteBinExp.translationSubgroup n → ℝ) (hr : ∀ h, 1 < r h ∧ r h < 2) :
    let _ := booleanRainbowMetricSpace r hr
    ¬ IsIsoscelesFree (BooleanRainbowSpace n) := by
  dsimp only; let _ := booleanRainbowMetricSpace r hr; intro hfree
  have hcard : 3 ≤ Fintype.card (DiscreteBinExp n) := by
    rw [DiscreteBinExp.card]; calc 3 ≤ 2 ^ 2 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  obtain ⟨y, hy0⟩ : ∃ y : DiscreteBinExp n, y ≠ 0 := by
    by_contra h; push Not at h
    exact absurd (Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun a b ↦ (h a).trans (h b).symm⟩) (by omega)
  obtain ⟨z, hz0, hzy⟩ : ∃ z : DiscreteBinExp n, z ≠ 0 ∧ z ≠ y := by
    by_contra h; push Not at h
    have hsub : (Finset.univ : Finset (DiscreteBinExp n)) ⊆ {0, y} := fun a _ ↦ by
      by_cases ha0 : a = 0 <;> simp_all
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ] at hle; omega
  have hd : dist (⟨0, 0⟩ : BooleanRainbowSpace n) ⟨y, 0⟩ =
      dist (⟨0, 0⟩ : BooleanRainbowSpace n) ⟨z, 0⟩ := by
    rw [RainbowDuplicate.dist_eq, RainbowDuplicate.dist_eq]
    simp [RainbowDuplicate.distFun_same, DiscreteBinExp.dist_eq, hy0.symm, hz0.symm]
  exact hzy (congrArg RainbowDuplicate.pt (hfree.eq_of_dist_eq hd)).symm

/-- For every $n \ge 2$, there exists an injective $r : H \to (1, 2)$ giving a Boolean
non-isosceles-free `BooleanRainbowSpace n`. -/
theorem booleanRainbowSpace_example {n : ℕ} (hn : 2 ≤ n) :
    ∃ (r : DiscreteBinExp.translationSubgroup n → ℝ) (hr : ∀ h, 1 < r h ∧ r h < 2),
      Function.Injective r ∧
      let _ := booleanRainbowMetricSpace r hr
      IsBooleanMetricSpace (BooleanRainbowSpace n) ∧ ¬ IsIsoscelesFree (BooleanRainbowSpace n) := by
  classical
  have _ : Fintype (DiscreteBinExp.translationSubgroup n) :=
    Fintype.ofEquiv (DiscreteBinExp n)
      (Equiv.ofBijective (fun c ↦ ⟨DiscreteBinExp.transIso c, ⟨c, rfl⟩⟩)
        ⟨fun _ _ h ↦ by simpa [DiscreteBinExp.transIso_apply] using
            DFunLike.congr_fun (congrArg Subtype.val h) 0, fun ⟨_, c, rfl⟩ ↦ ⟨c, rfl⟩⟩)
  let e := Fintype.equivFin (DiscreteBinExp.translationSubgroup n)
  let K := Fintype.card (DiscreteBinExp.translationSubgroup n)
  let r : DiscreteBinExp.translationSubgroup n → ℝ :=
    fun h ↦ 1 + (((e h : ℕ) : ℝ) + 1) / ((K : ℝ) + 1)
  have hr : ∀ h, 1 < r h ∧ r h < 2 := fun h ↦ by
    have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hnum : (0 : ℝ) < ((e h : ℕ) : ℝ) + 1 := by positivity
    have hlt : ((e h : ℕ) : ℝ) + 1 < (K : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ (e h).isLt
    dsimp only [r]; exact ⟨by linarith [div_pos hnum hK], by linarith [(div_lt_one hK).mpr hlt]⟩
  have hr_inj : Function.Injective r := fun h₁ h₂ heq ↦ by
    dsimp only [r] at heq
    have h1 : (((e h₁ : ℕ) : ℝ) + 1) = (((e h₂ : ℕ) : ℝ) + 1) :=
      (div_left_inj₀ (by positivity : ((K : ℝ) + 1) ≠ 0)).mp (by linarith)
    exact e.injective (Fin.ext (Nat.cast_injective (by linarith : ((e h₁ : ℕ) : ℝ) = (e h₂ : ℕ))))
  exact ⟨r, hr, hr_inj, booleanRainbowSpace_isBooleanMetricSpace r hr hr_inj,
    booleanRainbowSpace_not_isIsoscelesFree hn r hr⟩

end AdmissibleAndBooleanExample

end Papers.arxiv_2305_03163
