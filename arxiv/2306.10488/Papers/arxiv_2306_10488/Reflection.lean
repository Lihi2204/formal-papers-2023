module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.Energy

/-!
# Hyperplane Reflection Energy-Increase Engine and Cyclic-Interval Separation

Formalization of the affine hyperplane reflection operator, its distance-increasing properties
across hyperplanes, strict monotonicity of `pairEnergyWithBot` under pairwise distance increases,
and the half-space cyclic-interval separation lemma (Claim (a)) from Shiu-Yuen Cheng and Zhongzi
Wang, *Distributions of points on non-extensible closed curves in $\mathbb{R}^3$ realizing maximum
energies* (`arXiv:2306.10488`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».reflectHyperplane`,
  `Papers.«arxiv-2306.10488».isometry_reflectHyperplane`,
  `Papers.«arxiv-2306.10488».dist_reflectHyperplane_sq_sub`,
  `Papers.«arxiv-2306.10488».dist_le_dist_reflectHyperplane`,
  `Papers.«arxiv-2306.10488».dist_lt_dist_reflectHyperplane`.
* `Papers.«arxiv-2306.10488».evalIoiWithBot_lt_of_lt`,
  `Papers.«arxiv-2306.10488».evalIoiWithBot_le_of_le`,
  `Papers.«arxiv-2306.10488».pairEnergyWithBot_lt_of_dist_le_and_lt`,
  `Papers.«arxiv-2306.10488».pairEnergyWithBot_ne_bot_of_isMax`.
* `Papers.«arxiv-2306.10488».exists_gt_pairEnergyWithBot_of_hyperplane_split`,
  `Papers.«arxiv-2306.10488».hyperplane_indices_cyclic_arc`.

## Source correspondence

* Section 3 (`Cheng-Wang_4.tex`, lines 442–502): reflection across a hyperplane or line to increase
  pairwise distances between separated arcs, and Claim (a) (`hyperplane_indices_cyclic_arc`).

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Real RealInnerProductSpace

namespace Papers.arxiv_2306_10488

/-! ### Section 1: Hyperplane Reflection Geometry -/

section ReflectionGeometry

/-- Reflection of a point `x` across the affine hyperplane `{y | ⟪y - p₀, ν⟫ = 0}` with unit
normal `ν`. -/
noncomputable def reflectHyperplane {d : ℕ} (p₀ ν x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x - (2 * ⟪x - p₀, ν⟫) • ν

/-- Definitional unfolding of `reflectHyperplane`. -/
theorem reflectHyperplane_def {d : ℕ} (p₀ ν x : EuclideanSpace ℝ (Fin d)) :
    reflectHyperplane p₀ ν x = x - (2 * ⟪x - p₀, ν⟫) • ν := by rfl

/-- Reflection across `{y | ⟪y - p₀, ν⟫ = 0}` fixes every point on the hyperplane. -/
theorem reflectHyperplane_eq_self_of_inner_eq_zero {d : ℕ} {p₀ ν x : EuclideanSpace ℝ (Fin d)}
    (hx : ⟪x - p₀, ν⟫ = 0) : reflectHyperplane p₀ ν x = x := by
  simp [reflectHyperplane_def, hx]

/-- Reflection across an affine hyperplane with unit normal `ν` is an isometry. -/
theorem isometry_reflectHyperplane {d : ℕ} (p₀ : EuclideanSpace ℝ (Fin d))
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) :
    Isometry (reflectHyperplane p₀ ν) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsub : reflectHyperplane p₀ ν x - reflectHyperplane p₀ ν y =
      (x - y) - (2 * ⟪x - y, ν⟫) • ν := by
    rw [reflectHyperplane_def, reflectHyperplane_def]
    have hin : ⟪x - p₀, ν⟫ - ⟪y - p₀, ν⟫ = ⟪x - y, ν⟫ := by
      rw [← inner_sub_left, show (x - p₀) - (y - p₀) = x - y by abel]
    rw [← hin]
    module
  rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hν, mul_one, inner_smul_right, sq_abs]
  ring

/-- Exact squared-distance change under reflecting one endpoint across `{z | ⟪z - p₀, ν⟫ = 0}`. -/
theorem dist_reflectHyperplane_sq_sub {d : ℕ} (p₀ : EuclideanSpace ℝ (Fin d))
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) (x y : EuclideanSpace ℝ (Fin d)) :
    dist (reflectHyperplane p₀ ν x) y ^ 2 - dist x y ^ 2 =
      4 * ⟪x - p₀, ν⟫ * ⟪y - p₀, ν⟫ := by
  rw [dist_eq_norm, dist_eq_norm, reflectHyperplane_def]
  have hsub : x - (2 * ⟪x - p₀, ν⟫) • ν - y = (x - y) - (2 * ⟪x - p₀, ν⟫) • ν := by abel
  have hin : ⟪x - y, ν⟫ = ⟪x - p₀, ν⟫ - ⟪y - p₀, ν⟫ := by
    rw [← inner_sub_left, show (x - p₀) - (y - p₀) = x - y by abel]
  rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hν, mul_one, inner_smul_right, sq_abs,
    hin]
  ring

/-- Reflecting one of two points on the same closed side of a hyperplane cannot decrease their
distance. -/
theorem dist_le_dist_reflectHyperplane {d : ℕ} {p₀ ν x y : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1) (hx : ⟪x - p₀, ν⟫ ≤ 0) (hy : ⟪y - p₀, ν⟫ ≤ 0) :
    dist x y ≤ dist (reflectHyperplane p₀ ν x) y := by
  have hsq : dist x y ^ 2 ≤ dist (reflectHyperplane p₀ ν x) y ^ 2 := by
    have h := dist_reflectHyperplane_sq_sub p₀ hν x y; nlinarith
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := reflectHyperplane p₀ ν x) (y := y)]

/-- Reflecting one of two points strictly on the same side of a hyperplane strictly increases their
distance. -/
theorem dist_lt_dist_reflectHyperplane {d : ℕ} {p₀ ν x y : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1) (hx : ⟪x - p₀, ν⟫ < 0) (hy : ⟪y - p₀, ν⟫ < 0) :
    dist x y < dist (reflectHyperplane p₀ ν x) y := by
  have hsq : dist x y ^ 2 < dist (reflectHyperplane p₀ ν x) y ^ 2 := by
    have h := dist_reflectHyperplane_sq_sub p₀ hν x y; nlinarith
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := reflectHyperplane p₀ ν x) (y := y)]

end ReflectionGeometry

/-! ### Section 2: Pairwise Energy Monotonicity and Cyclic-Arc Reflection -/

section ReflectionEnergy

/-- Strict monotonicity of `Polygon.evalIoiWithBot f` on `[0, ∞)` when `f` is strictly increasing
on `(0, ∞)`. -/
theorem evalIoiWithBot_lt_of_lt {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0)) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) :
    Polygon.evalIoiWithBot f x < Polygon.evalIoiWithBot f y := by
  have hy : 0 < y := lt_of_le_of_lt hx hxy
  rw [Polygon.evalIoiWithBot_of_pos f hy]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · by_cases hbdd : BddBelow (f '' Set.Ioi 0)
    · rw [Polygon.evalIoiWithBot_of_nonpos_of_bddBelow f le_rfl hbdd, WithBot.coe_lt_coe]
      exact lt_of_le_of_lt (csInf_le hbdd ⟨y / 2, half_pos hy, rfl⟩)
        (hf (half_pos hy) hy (half_lt_self hy))
    · rw [Polygon.evalIoiWithBot_of_nonpos_of_not_bddBelow f le_rfl hbdd]
      exact WithBot.bot_lt_coe _
  · rw [Polygon.evalIoiWithBot_of_pos f hx_pos, WithBot.coe_lt_coe]
    exact hf hx_pos hy hxy

/-- Monotonicity of `Polygon.evalIoiWithBot f` on `[0, ∞)` when `f` is strictly increasing on
`(0, ∞)`. -/
theorem evalIoiWithBot_le_of_le {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0)) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    Polygon.evalIoiWithBot f x ≤ Polygon.evalIoiWithBot f y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (evalIoiWithBot_lt_of_lt hf hx hlt).le

private lemma withBot_coe_unbotD_eq {a : WithBot ℝ} (ha : a ≠ ⊥) :
    ((WithBot.unbotD (0 : ℝ) a : ℝ) : WithBot ℝ) = a := by
  cases a with
  | bot => exact absurd rfl ha
  | coe x => rfl

/-- Explicit index formula for iterated `finRotate n`. -/
theorem finRotate_iterate_val_eq_mod {n : ℕ} (k : ℕ) (i : Fin n) :
    ((finRotate n)^[k] i : ℕ) = (i.val + k) % n := by
  rw [show (finRotate n)^[k] i = (finRotate n ^ k) i from by rw [Equiv.Perm.coe_pow],
    Fin.coe_finRotate_pow]

/-- Forward cyclic offset between any two indices `a, b : Fin n`. -/
theorem exists_finRotate_offset {n : ℕ} (a b : Fin n) :
    ∃ d < n, (finRotate n)^[d] a = b ∧ (d = 0 ↔ a = b) := by
  have hn : 0 < n := by have := a.isLt; omega
  let d := (b.val + n - a.val) % n
  have hd_eq : d = if a.val ≤ b.val then b.val - a.val else b.val + n - a.val := by
    dsimp only [d]; split_ifs with h
    · rw [show b.val + n - a.val = (b.val - a.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  refine ⟨d, Nat.mod_lt _ hn, ?_, ?_⟩
  · ext; rw [finRotate_iterate_val_eq_mod, hd_eq]
    split_ifs with h
    · rw [show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt b.isLt]
    · rw [show a.val + (b.val + n - a.val) = b.val + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt b.isLt]
  · rw [hd_eq, Fin.ext_iff]; split_ifs <;> omega

/-- Vertex evaluation of iterated cyclic polygon rotation. -/
theorem polygon_rotate_iterate_apply {P : Type*} {n : ℕ} (poly : Polygon P n) :
    ∀ (m : ℕ) (i : Fin n), (Polygon.rotate^[m] poly) i = poly ((finRotate n)^[m] i) := by
  intro m; induction m with
  | zero => intro i; rfl
  | succ m ih => intro i; rw [Function.iterate_succ_apply', Polygon.rotate_apply, ih,
      Function.iterate_succ_apply]

/-- Iterated cyclic rotation preserves `IsUnitBoundedEdges`. -/
theorem isUnitBoundedEdges_rotate_iterate {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    {poly : Polygon P n} (h : IsUnitBoundedEdges poly) (m : ℕ) :
    IsUnitBoundedEdges (Polygon.rotate^[m] poly) := by
  rw [isUnitBoundedEdges_iff] at h ⊢
  intro i
  rw [Polygon.edgeLength_def, polygon_rotate_iterate_apply, polygon_rotate_iterate_apply,
    show (finRotate n)^[m] (finRotate n i) = finRotate n ((finRotate n)^[m] i) by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'], ← Polygon.edgeLength_def]
  exact h ((finRotate n)^[m] i)

/-- Iterated cyclic rotation preserves `pairEnergyWithBot`. -/
theorem pairEnergyWithBot_rotate_iterate {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) (poly : Polygon P n) (m : ℕ) :
    pairEnergyWithBot f (Polygon.rotate^[m] poly) = pairEnergyWithBot f poly := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', pairEnergyWithBot_rotate, ih]

/-- If `pairEnergyWithBot f poly ≠ ⊥`, all pairwise distances in `poly'` are at least those in
`poly`, and at least one pair has strictly larger distance, then `pairEnergyWithBot f` strictly
increases for any strictly increasing `f : (0, ∞) → ℝ`. -/
theorem pairEnergyWithBot_lt_of_dist_le_and_lt {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0)) {poly poly' : Polygon P n}
    (hne_bot : pairEnergyWithBot f poly ≠ ⊥)
    (hle : ∀ p q : Fin n, p < q → dist (poly p) (poly q) ≤ dist (poly' p) (poly' q))
    (hlt : ∃ p q : Fin n, p < q ∧ dist (poly p) (poly q) < dist (poly' p) (poly' q)) :
    pairEnergyWithBot f poly < pairEnergyWithBot f poly' := by
  have hnb : ∀ p : Fin n, ∀ q ∈ Finset.Ioi p,
      Polygon.evalIoiWithBot f (dist (poly p) (poly q)) ≠ ⊥ := fun p q hq hbot ↦ by
    apply hne_bot
    rw [pairEnergyWithBot_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ hq, hbot, WithBot.bot_add, WithBot.bot_add]
  have hle_t : ∀ p : Fin n, ∀ q ∈ Finset.Ioi p,
      Polygon.evalIoiWithBot f (dist (poly p) (poly q)) ≤
        Polygon.evalIoiWithBot f (dist (poly' p) (poly' q)) := fun p q hq ↦
    evalIoiWithBot_le_of_le hf dist_nonneg (hle p q (Finset.mem_Ioi.mp hq))
  have hnb' : ∀ p : Fin n, ∀ q ∈ Finset.Ioi p,
      Polygon.evalIoiWithBot f (dist (poly' p) (poly' q)) ≠ ⊥ := fun p q hq hbot ↦
    hnb p q hq (le_bot_iff.mp (hbot ▸ hle_t p q hq))
  let val : Polygon P n → Fin n → Fin n → ℝ := fun r p q ↦
    WithBot.unbotD (0 : ℝ) (Polygon.evalIoiWithBot f (dist (r p) (r q)))
  have hcoe : ∀ r : Polygon P n,
      (∀ p : Fin n, ∀ q ∈ Finset.Ioi p, Polygon.evalIoiWithBot f (dist (r p) (r q)) ≠ ⊥) →
      pairEnergyWithBot f r = ((∑ p : Fin n, ∑ q ∈ Finset.Ioi p, val r p q : ℝ) : WithBot ℝ) :=
    fun r hr ↦ by
      rw [pairEnergyWithBot_def, WithBot.coe_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [WithBot.coe_sum]
      exact Finset.sum_congr rfl fun q hq ↦ (withBot_coe_unbotD_eq (hr p q hq)).symm
  rw [hcoe poly hnb, hcoe poly' hnb', WithBot.coe_lt_coe]
  obtain ⟨p₀, q₀, hpq₀, hdist₀⟩ := hlt
  have hval_le : ∀ p : Fin n, ∀ q ∈ Finset.Ioi p, val poly p q ≤ val poly' p q := fun p q hq ↦ by
    have h1 := hle_t p q hq
    rw [← withBot_coe_unbotD_eq (hnb p q hq), ← withBot_coe_unbotD_eq (hnb' p q hq),
      WithBot.coe_le_coe] at h1
    exact h1
  refine Finset.sum_lt_sum (fun p _ ↦ Finset.sum_le_sum fun q hq ↦ hval_le p q hq)
    ⟨p₀, Finset.mem_univ p₀, Finset.sum_lt_sum (fun q hq ↦ hval_le p₀ q hq)
      ⟨q₀, Finset.mem_Ioi.mpr hpq₀, ?_⟩⟩
  have hstrict := evalIoiWithBot_lt_of_lt hf dist_nonneg hdist₀
  rw [← withBot_coe_unbotD_eq (hnb p₀ q₀ (Finset.mem_Ioi.mpr hpq₀)),
    ← withBot_coe_unbotD_eq (hnb' p₀ q₀ (Finset.mem_Ioi.mpr hpq₀)),
    WithBot.coe_lt_coe] at hstrict
  exact hstrict

/-- Main hyperplane reflection energy-increase theorem: if all vertices lie in a closed half-space
`{x | ⟪x - p₀, ν⟫ ≤ 0}` and two vertices `a`, `(finRotate n)^[k] a` on the bounding hyperplane
separate two strictly interior vertices on the two complementary open cyclic arcs, then reflecting
one arc across the hyperplane preserves `IsUnitBoundedEdges` and strictly increases
`pairEnergyWithBot f`. -/
theorem exists_gt_pairEnergyWithBot_of_hyperplane_split {d n : ℕ} (hn : 2 ≤ n)
    {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {poly : Polygon (EuclideanSpace ℝ (Fin d)) n} (hpoly : IsUnitBoundedEdges poly)
    (hne_bot : pairEnergyWithBot f poly ≠ ⊥)
    {p₀ ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (hle : ∀ i : Fin n, ⟪poly i - p₀, ν⟫ ≤ 0)
    {a : Fin n} {k : ℕ} (_hk1 : 1 ≤ k) (hkn : k < n)
    (ha : ⟪poly a - p₀, ν⟫ = 0)
    (hk : ⟪poly ((finRotate n)^[k] a) - p₀, ν⟫ = 0)
    (hs₁ : ∃ s₁ : ℕ, 0 < s₁ ∧ s₁ < k ∧ ⟪poly ((finRotate n)^[s₁] a) - p₀, ν⟫ < 0)
    (hs₂ : ∃ s₂ : ℕ, k < s₂ ∧ s₂ < n ∧ ⟪poly ((finRotate n)^[s₂] a) - p₀, ν⟫ < 0) :
    ∃ poly' : Polygon (EuclideanSpace ℝ (Fin d)) n,
      IsUnitBoundedEdges poly' ∧ pairEnergyWithBot f poly < pairEnergyWithBot f poly' := by
  let poly₀ : Polygon (EuclideanSpace ℝ (Fin d)) n := Polygon.rotate^[a.val] poly
  have hpoly₀ : IsUnitBoundedEdges poly₀ := isUnitBoundedEdges_rotate_iterate hpoly a.val
  have henergy₀ : pairEnergyWithBot f poly₀ = pairEnergyWithBot f poly :=
    pairEnergyWithBot_rotate_iterate f poly a.val
  have hidx_eq : ∀ s : ℕ, (hs : s < n) → poly₀ ⟨s, hs⟩ = poly ((finRotate n)^[s] a) :=
    fun s hs ↦ by
      dsimp only [poly₀]; rw [polygon_rotate_iterate_apply]; congr 1; ext
      rw [finRotate_iterate_val_eq_mod, finRotate_iterate_val_eq_mod, add_comm]
  have hle₀ : ∀ i : Fin n, ⟪poly₀ i - p₀, ν⟫ ≤ 0 := fun i ↦ by
    rw [show i = ⟨i.val, i.isLt⟩ from rfl, hidx_eq i.val i.isLt]; exact hle _
  let poly' : Polygon (EuclideanSpace ℝ (Fin d)) n :=
    ⟨fun i ↦ if i.val ≤ k then reflectHyperplane p₀ ν (poly₀ i) else poly₀ i⟩
  have hfix0 : poly' ⟨0, by omega⟩ = poly₀ ⟨0, by omega⟩ := by
    have h0 : ⟪poly₀ ⟨0, by omega⟩ - p₀, ν⟫ = 0 := by
      rw [hidx_eq 0 (by omega), Function.iterate_zero_apply]; exact ha
    change (if 0 ≤ k then reflectHyperplane p₀ ν (poly₀ ⟨0, by omega⟩)
      else poly₀ ⟨0, by omega⟩) = _
    simp [reflectHyperplane_eq_self_of_inner_eq_zero h0]
  have hfixk : poly' ⟨k, hkn⟩ = poly₀ ⟨k, hkn⟩ := by
    have hk' : ⟪poly₀ ⟨k, hkn⟩ - p₀, ν⟫ = 0 := by rw [hidx_eq k hkn]; exact hk
    change (if k ≤ k then reflectHyperplane p₀ ν (poly₀ ⟨k, hkn⟩) else poly₀ ⟨k, hkn⟩) = _
    simp [reflectHyperplane_eq_self_of_inner_eq_zero hk']
  have hpoly' : IsUnitBoundedEdges poly' := by
    rw [isUnitBoundedEdges_iff] at hpoly₀ ⊢
    intro i
    have hdist_eq : dist (poly' i) (poly' (finRotate n i)) =
        dist (poly₀ i) (poly₀ (finRotate n i)) := by
      rcases lt_trichotomy i.val k with hlt | heq | hgt
      · have hrot : (finRotate n i : ℕ) = i.val + 1 :=
          Fin.coe_finRotate_of_add_one_lt (by omega)
        change dist (if i.val ≤ k then reflectHyperplane p₀ ν (poly₀ i) else poly₀ i)
          (if (finRotate n i).val ≤ k then reflectHyperplane p₀ ν (poly₀ (finRotate n i))
            else poly₀ (finRotate n i)) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
          (isometry_reflectHyperplane p₀ hν).dist_eq]
      · rw [show i = ⟨k, hkn⟩ from Fin.ext heq, hfixk]
        rcases eq_or_lt_of_le (show k + 1 ≤ n by omega) with hlast | hlt
        · rw [show finRotate n ⟨k, hkn⟩ = ⟨0, by omega⟩ from
            Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [hlast]), hfix0]
        · have hrot : (finRotate n ⟨k, hkn⟩ : ℕ) = k + 1 := Fin.coe_finRotate_of_add_one_lt hlt
          change dist _ (if (finRotate n ⟨k, hkn⟩).val ≤ k then _ else _) = _
          rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      · rcases eq_or_lt_of_le (show i.val + 1 ≤ n from i.isLt) with hlast | hlt
        · rw [show finRotate n i = ⟨0, by omega⟩ from
            Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [hlast]), hfix0]
          change dist (if i.val ≤ k then _ else _) _ = _
          rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        · have hrot : (finRotate n i : ℕ) = i.val + 1 := Fin.coe_finRotate_of_add_one_lt hlt
          change dist (if i.val ≤ k then _ else _) (if (finRotate n i).val ≤ k then _ else _) = _
          rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
    rw [Polygon.edgeLength_def, hdist_eq, ← Polygon.edgeLength_def]
    exact hpoly₀ i
  refine ⟨poly', hpoly', ?_⟩
  rw [← henergy₀]
  refine pairEnergyWithBot_lt_of_dist_le_and_lt hf (henergy₀.symm ▸ hne_bot) ?_ ?_
  · intro p q hpq
    change dist (poly₀ p) (poly₀ q) ≤
      dist (if p.val ≤ k then reflectHyperplane p₀ ν (poly₀ p) else poly₀ p)
        (if q.val ≤ k then reflectHyperplane p₀ ν (poly₀ q) else poly₀ q)
    split_ifs with hp hq
    · rw [(isometry_reflectHyperplane p₀ hν).dist_eq]
    · exact dist_le_dist_reflectHyperplane hν (hle₀ p) (hle₀ q)
    · exfalso; have := Fin.lt_def.mp hpq; omega
    · exact le_rfl
  · obtain ⟨s₁, hs₁_pos, hs₁_lt, hs₁_neg⟩ := hs₁
    obtain ⟨s₂, hs₂_gt, hs₂_lt, hs₂_neg⟩ := hs₂
    refine ⟨⟨s₁, by omega⟩, ⟨s₂, hs₂_lt⟩, Fin.mk_lt_mk.mpr (by omega), ?_⟩
    change dist (poly₀ ⟨s₁, by omega⟩) (poly₀ ⟨s₂, hs₂_lt⟩) <
      dist (if s₁ ≤ k then reflectHyperplane p₀ ν (poly₀ ⟨s₁, by omega⟩) else poly₀ ⟨s₁, by omega⟩)
        (if s₂ ≤ k then reflectHyperplane p₀ ν (poly₀ ⟨s₂, hs₂_lt⟩) else poly₀ ⟨s₂, hs₂_lt⟩)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs₁_lt.le h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs₂_gt)]
    exact dist_lt_dist_reflectHyperplane hν
      (by rw [hidx_eq s₁ (by omega)]; exact hs₁_neg) (by rw [hidx_eq s₂ hs₂_lt]; exact hs₂_neg)

private noncomputable def embed2d {d : ℕ} (hd : 2 ≤ d) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) :=
  fun v ↦ v 0 • EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩ +
    v 1 • EuclideanSpace.basisFun (Fin d) ℝ ⟨1, by omega⟩

private lemma isometry_embed2d {d : ℕ} (hd : 2 ≤ d) : Isometry (embed2d hd) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsub : embed2d hd x - embed2d hd y =
      (x 0 - y 0) • EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩ +
        (x 1 - y 1) • EuclideanSpace.basisFun (Fin d) ℝ ⟨1, by omega⟩ := by
    simp only [embed2d, sub_smul]; abel
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  rw [hsub, norm_add_sq_real, norm_smul, norm_smul, b.orthonormal.1 ⟨0, by omega⟩,
    b.orthonormal.1 ⟨1, by omega⟩, inner_smul_left, inner_smul_right, b.orthonormal.2 h01,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs, PiLp.sub_apply]

/-- Every maximizer of `pairEnergyWithBot f` over `IsUnitBoundedEdges` polygons in `ℝ^d` (`2 ≤ d`,
`2 ≤ n`) has energy `≠ ⊥`. -/
theorem pairEnergyWithBot_ne_bot_of_isMax {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {f : ℝ → ℝ}
    {poly : Polygon (EuclideanSpace ℝ (Fin d)) n}
    (hmax : ∀ q : Polygon (EuclideanSpace ℝ (Fin d)) n, IsUnitBoundedEdges q →
      pairEnergyWithBot f q ≤ pairEnergyWithBot f poly) :
    pairEnergyWithBot f poly ≠ ⊥ := by
  let u : Polygon (EuclideanSpace ℝ (Fin d)) n := (Polygon.unitRegular n 0 0).map (embed2d hd)
  have hu_edge : IsUnitBoundedEdges u := by
    rw [isUnitBoundedEdges_iff]; intro i
    dsimp only [u]
    rw [Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply,
      (isometry_embed2d hd).dist_eq, ← Polygon.edgeLength_def, Polygon.edgeLength_unitRegular hn]
  have hu_pos : ∀ p q : Fin n, p < q → 0 < dist (u p) (u q) := fun p q hpq ↦ by
    have h1 := one_le_dist_unitRegularSpace hn hpq.ne
    rw [unitRegularSpace_apply, unitRegularSpace_apply, isometry_stdEmbed23.dist_eq] at h1
    dsimp only [u]
    rw [Polygon.map_apply, Polygon.map_apply, (isometry_embed2d hd).dist_eq]
    linarith
  have hu_ne : pairEnergyWithBot f u ≠ ⊥ := by
    rw [pairEnergyWithBot_eq_coe_of_pos f hu_pos]; exact WithBot.coe_ne_bot
  intro hbot
  exact hu_ne (le_bot_iff.mp (hbot ▸ hmax u hu_edge))

/-- Half-space cyclic-interval property: for any maximizer in `ℝ^d` (`2 ≤ d`, `2 ≤ n`) lying in a
closed half-space `{x | ⟪x - p₀, ν⟫ ≤ 0}`, if two vertices `a` and `(finRotate n)^[k] a` lie on the
bounding hyperplane, then at least one of the two cyclic arcs between them lies entirely in that
hyperplane. -/
theorem hyperplane_indices_cyclic_arc {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    {poly : Polygon (EuclideanSpace ℝ (Fin d)) n} (hpoly : IsUnitBoundedEdges poly)
    (hmax : ∀ q : Polygon (EuclideanSpace ℝ (Fin d)) n, IsUnitBoundedEdges q →
      pairEnergyWithBot f q ≤ pairEnergyWithBot f poly)
    {p₀ ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (hle : ∀ i : Fin n, ⟪poly i - p₀, ν⟫ ≤ 0)
    {a : Fin n} {k : ℕ} (hkn : k < n)
    (ha : ⟪poly a - p₀, ν⟫ = 0)
    (hk : ⟪poly ((finRotate n)^[k] a) - p₀, ν⟫ = 0) :
    (∀ s : ℕ, s ≤ k → ⟪poly ((finRotate n)^[s] a) - p₀, ν⟫ = 0) ∨
    (∀ s : ℕ, k ≤ s → s ≤ n → ⟪poly ((finRotate n)^[s] a) - p₀, ν⟫ = 0) := by
  by_cases hk0 : k = 0
  · exact Or.inl fun s hs ↦ by simpa [show s = 0 by omega] using ha
  · by_contra hcontra
    push Not at hcontra
    obtain ⟨⟨s₁, hs₁_le, hs₁_ne⟩, ⟨s₂, hs₂_ge, hs₂_le, hs₂_ne⟩⟩ := hcontra
    have hs₁_pos : 0 < s₁ := Nat.pos_of_ne_zero fun h ↦ hs₁_ne (by simpa [h] using ha)
    have hs₁_lt : s₁ < k := lt_of_le_of_ne hs₁_le fun h ↦ hs₁_ne (by simpa [h] using hk)
    have hs₂_gt : k < s₂ := lt_of_le_of_ne hs₂_ge fun h ↦ hs₂_ne (by simpa [← h] using hk)
    have hs₂_lt : s₂ < n := lt_of_le_of_ne hs₂_le fun h ↦ by
      have hrot : (finRotate n)^[n] a = a := by
        ext; rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      exact hs₂_ne (by simpa [h, hrot] using ha)
    obtain ⟨poly', hpoly', hgt⟩ := exists_gt_pairEnergyWithBot_of_hyperplane_split hn hf hpoly
      (pairEnergyWithBot_ne_bot_of_isMax hd hn hmax) hν hle (by omega) hkn ha hk
      ⟨s₁, hs₁_pos, hs₁_lt, lt_of_le_of_ne (hle _) hs₁_ne⟩
      ⟨s₂, hs₂_gt, hs₂_lt, lt_of_le_of_ne (hle _) hs₂_ne⟩
    exact (hmax poly' hpoly').not_gt hgt

end ReflectionEnergy

end Papers.arxiv_2306_10488
