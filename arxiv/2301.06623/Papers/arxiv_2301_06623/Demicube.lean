module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Universal minima of
   potentials of certain spherical designs contained in the fewest parallel hyperplanes",
   arXiv:2301.06623, https://arxiv.org/abs/2301.06623. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06623.Defs

import Mathlib.Data.Nat.Bitwise

/-!
# Inscribed Cube, Cross-Polytope, and $d$-Demicube (`Section \ref{cube}`)

Foundational geometry of the inscribed cube $U_d$, the regular cross-polytope $\omega_{2d}^\ast$,
and the $d$-demicube / antidemicube configurations $\overline{\omega}^d, \widetilde{\omega}^d$
from §3 (`main.tex` lines 337–354) of Sergiy Borodachov's paper *"Universal minima of potentials
of certain spherical designs contained in the fewest parallel hyperplanes"* (`arXiv:2301.06623`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.06623».cubeSet`, `Papers.«arxiv-2301.06623».cubeVertex`: the inscribed
  cube vertices $U_d \subset S^{d-1}$ and their sign parameterization.
* `Papers.«arxiv-2301.06623».crossPolytopeConfig`: the regular cross-polytope
  $\omega_{2d}^\ast = \{\pm e_1, \ldots, \pm e_d\}$ on $S^{d-1}$.
* `Papers.«arxiv-2301.06623».demicubeConfig`, `Papers.«arxiv-2301.06623».antidemicubeConfig`:
  the $d$-demicube $\overline{\omega}^d$ (even parity) and $\widetilde{\omega}^d$ (odd parity),
  with disjoint union $U_d$, antipodal symmetry for even $d$, and negation swap for odd $d$.
* `Papers.«arxiv-2301.06623».dualConfig_crossPolytopeConfig`,
  `Papers.«arxiv-2301.06623».dualConfigSet_cubeSet`: $\mathcal{D}_2(\omega_{2d}^\ast) = U_d$
  and $\mathcal{D}_2(U_d) = \omega_{2d}^\ast$ for $d \ge 2$.

## Source correspondence & errata

* `main.tex` lines 337–354. Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_06623

open Finset Metric Quadrature Set
open scoped RealInnerProductSpace

private abbrev VecD (d : ℕ) := EuclideanSpace ℝ (Fin ((d - 1) + 1))

/-! ### 1. Inscribed Cube, Cross-Polytope, Demicube, and Antidemicube -/

private theorem cast_dim_eq {d : ℕ} (hd : 1 ≤ d) : (((d - 1) + 1 : ℕ) : ℝ) = (d : ℝ) := by
  have : (d - 1) + 1 = d := Nat.sub_add_cancel hd
  rw [this]

private theorem inv_sqrt_pos {d : ℕ} (hd : 1 ≤ d) : (0 : ℝ) < 1 / Real.sqrt d :=
  div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))

private theorem inv_sqrt_ne_neg {d : ℕ} (hd : 1 ≤ d) :
    (1 / Real.sqrt d : ℝ) ≠ -(1 / Real.sqrt d) := by
  have h := inv_sqrt_pos hd; linarith

private theorem unitSphere_sum_sq_eq_one {d : ℕ} (x : UnitSphere (d - 1)) :
    ∑ i : Fin ((d - 1) + 1), (x : VecD d) i ^ 2 = 1 := by
  have h : ‖(x : VecD d)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h; simpa [Real.norm_eq_abs, sq_abs] using h

private theorem exists_coord_ne_zero {d : ℕ} (x : UnitSphere (d - 1)) :
    ∃ i : Fin ((d - 1) + 1), (x : VecD d) i ≠ 0 := by
  by_contra! hall
  have hsum := unitSphere_sum_sq_eq_one x
  have hz : ∑ i : Fin ((d - 1) + 1), (x : VecD d) i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_pow two_ne_zero]
  rw [hz] at hsum; norm_num at hsum

private theorem inner_single_one_left {d : ℕ} (i : Fin ((d - 1) + 1)) (v : VecD d) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

private theorem inner_single_one_right {d : ℕ} (v : VecD d) (i : Fin ((d - 1) + 1)) :
    ⟪v, EuclideanSpace.single i (1 : ℝ)⟫ = v i := by
  rw [real_inner_comm, inner_single_one_left]

private theorem sign_mul_decide_neg (v : ℝ) :
    (if decide (v < 0) then -(1 : ℝ) else 1) * v = |v| := by
  by_cases h : v < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

private theorem sign_mul_not_decide_neg (v : ℝ) :
    (if !decide (v < 0) then -(1 : ℝ) else 1) * v = -|v| := by
  by_cases h : v < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

private theorem mul_sign_inv_sqrt (v : ℝ) (d : ℕ) (b : Bool) :
    v * (if b then -(1 / Real.sqrt d) else 1 / Real.sqrt d) =
      ((if b then -(1 : ℝ) else 1) * v) / Real.sqrt d := by
  cases b <;> simp [div_eq_mul_inv]

private theorem encard_le_two_of_subset_pair {S : Set ℝ} {a b : ℝ} (h : S ⊆ {a, b}) :
    S.encard ≤ 2 :=
  (Set.encard_le_encard h).trans
    ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num))

private theorem encard_ge_three_of_lt {α : Type*} [LinearOrder α] {S : Set α} {a b c : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c) :
    ¬ S.encard ≤ 2 := by
  intro hle
  have hsub : ({a, b, c} : Set α) ⊆ S := by rintro t (rfl | rfl | rfl) <;> assumption
  have hnot : a ∉ ({b, c} : Set α) := by
    rintro (h | h); { exact hab.ne h }; { exact (hab.trans hbc).ne h }
  have h3 : ({a, b, c} : Set α).encard = 3 := by
    rw [Set.encard_insert_of_notMem hnot, Set.encard_pair hbc.ne]; norm_num
  have := h3 ▸ (Set.encard_le_encard hsub).trans hle
  norm_num at this

/-- The set `U_d ⊂ S^{d-1}` of vertices `(± 1/√d, ..., ± 1/√d)` of the inscribed cube
(`main.tex` line 343). -/
def cubeSet (d : ℕ) : Set (UnitSphere (d - 1)) :=
  {x : UnitSphere (d - 1) |
    ∀ i : Fin ((d - 1) + 1),
      (x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i = 1 / Real.sqrt d ∨
        (x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i = -(1 / Real.sqrt d)}

/-- Definitional unfolding of `cubeSet`. -/
theorem cubeSet_def (d : ℕ) :
    cubeSet d =
      {x : UnitSphere (d - 1) |
        ∀ i : Fin ((d - 1) + 1),
          (x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i = 1 / Real.sqrt d ∨
            (x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i = -(1 / Real.sqrt d)} := by rfl

/-- Membership characterization for `cubeSet`. -/
@[simp, grind =]
theorem mem_cubeSet_iff (d : ℕ) (x : UnitSphere (d - 1)) :
    x ∈ cubeSet d ↔
      ∀ i : Fin ((d - 1) + 1),
        (x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i = 1 / Real.sqrt d ∨
          (x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i = -(1 / Real.sqrt d) := by
  rw [cubeSet_def]; rfl

/-- Absolute-value coordinate characterization of `cubeSet`. -/
theorem mem_cubeSet_iff_abs {d : ℕ} (hd : 1 ≤ d) (x : UnitSphere (d - 1)) :
    x ∈ cubeSet d ↔
      ∀ i : Fin ((d - 1) + 1),
        |(x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i| = 1 / Real.sqrt d := by
  simp only [mem_cubeSet_iff, abs_eq (inv_sqrt_pos hd).le]

/-- Squared-coordinate characterization of `cubeSet`. -/
theorem mem_cubeSet_iff_sq {d : ℕ} (hd : 1 ≤ d) (x : UnitSphere (d - 1)) :
    x ∈ cubeSet d ↔
      ∀ i : Fin ((d - 1) + 1),
        (x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i ^ 2 = (d : ℝ)⁻¹ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : (1 / Real.sqrt d : ℝ) ^ 2 = (d : ℝ)⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le, one_div]
  simp only [mem_cubeSet_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ sq_eq_sq_iff_eq_or_eq_neg.mp ((h i).trans hsq.symm)⟩
  rcases h i with hi | hi <;> simp [hi, Real.sq_sqrt hd_pos.le]

/-- Antipodal invariance of `cubeSet`. -/
theorem neg_mem_cubeSet_iff {d : ℕ} (x : UnitSphere (d - 1)) :
    -x ∈ cubeSet d ↔ x ∈ cubeSet d := by
  simp only [mem_cubeSet_iff, coe_neg_sphere, PiLp.neg_apply, neg_eq_iff_eq_neg, neg_neg]
  exact forall_congr' fun _ ↦ or_comm

private theorem cubeVertex_mem_sphere (d : ℕ) (hd : 1 ≤ d) (s : Fin ((d - 1) + 1) → Bool) :
    WithLp.toLp 2 (fun i : Fin ((d - 1) + 1) ↦
      if s i then -(1 / Real.sqrt d) else 1 / Real.sqrt d) ∈ sphere (0 : VecD d) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let v : VecD d :=
    WithLp.toLp 2 (fun i ↦ if s i then -(1 / Real.sqrt d) else 1 / Real.sqrt d)
  have hsq_norm : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsq : ∀ i : Fin ((d - 1) + 1), ‖v i‖ ^ 2 = (d : ℝ)⁻¹ := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      cases s i <;> simp [v, Real.sq_sqrt hd_pos.le]
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      cast_dim_eq hd]
    exact mul_inv_cancel₀ hd_pos.ne'
  nlinarith [norm_nonneg v]

/-- Cube vertex in `cubeSet d` whose `i`-th coordinate is `-1/√d` if `s i = true` and
`1/√d` if `s i = false`. -/
def cubeVertex (d : ℕ) (hd : 1 ≤ d) (s : Fin ((d - 1) + 1) → Bool) : UnitSphere (d - 1) :=
  ⟨WithLp.toLp 2 (fun i ↦ if s i then -(1 / Real.sqrt d) else 1 / Real.sqrt d),
    cubeVertex_mem_sphere d hd s⟩

/-- Definitional unfolding of `cubeVertex` at the ambient Euclidean vector level. -/
theorem cubeVertex_def (d : ℕ) (hd : 1 ≤ d) (s : Fin ((d - 1) + 1) → Bool) :
    (cubeVertex d hd s : EuclideanSpace ℝ (Fin ((d - 1) + 1))) =
      WithLp.toLp 2 (fun i ↦ if s i then -(1 / Real.sqrt d) else 1 / Real.sqrt d) := by rfl

/-- Coordinate evaluation lemma for `cubeVertex`. -/
@[simp, grind =]
theorem cubeVertex_apply (d : ℕ) (hd : 1 ≤ d) (s : Fin ((d - 1) + 1) → Bool)
    (i : Fin ((d - 1) + 1)) :
    (cubeVertex d hd s : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i =
      if s i then -(1 / Real.sqrt d) else 1 / Real.sqrt d := by rfl

/-- Every `cubeVertex d hd s` belongs to `cubeSet d`. -/
theorem cubeVertex_mem_cubeSet (d : ℕ) (hd : 1 ≤ d) (s : Fin ((d - 1) + 1) → Bool) :
    cubeVertex d hd s ∈ cubeSet d := by
  rw [mem_cubeSet_iff]; intro i; rw [cubeVertex_apply]; cases s i <;> simp

/-- Sign-bit characterization of negative coordinates of `cubeVertex`. -/
theorem cubeVertex_lt_zero_iff (d : ℕ) (hd : 1 ≤ d) (s : Fin ((d - 1) + 1) → Bool)
    (i : Fin ((d - 1) + 1)) :
    (cubeVertex d hd s : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i < 0 ↔ s i = true := by
  rw [cubeVertex_apply]; have hpos := inv_sqrt_pos hd
  cases hs : s i
  · simp only [Bool.false_eq_true, ite_false, iff_false, not_lt]; exact hpos.le
  · simp only [ite_true, iff_true, neg_lt_zero]; exact hpos

/-- Injectivity of `cubeVertex d hd`. -/
theorem cubeVertex_injective (d : ℕ) (hd : 1 ≤ d) :
    Function.Injective (cubeVertex d hd) := fun s₁ s₂ h ↦ by
  ext i
  have hi := congrArg (fun x : UnitSphere (d - 1) ↦ (x : VecD d) i) h
  simp only [cubeVertex_apply] at hi
  cases h₁ : s₁ i <;> cases h₂ : s₂ i <;>
    simp only [h₁, h₂, ite_true, ite_false, Bool.false_eq_true] at hi
  · rfl
  · exfalso; exact inv_sqrt_ne_neg hd hi
  · exfalso; exact inv_sqrt_ne_neg hd hi.symm
  · rfl

private theorem cubeVertex_eq_of_mem_cubeSet {d : ℕ} (hd : 1 ≤ d) {x : UnitSphere (d - 1)}
    (hx : x ∈ cubeSet d) :
    cubeVertex d hd (fun i ↦ decide ((x : VecD d) i < 0)) = x := by
  apply Subtype.ext; apply PiLp.ext; intro i; rw [cubeVertex_apply]
  have hpos := inv_sqrt_pos hd
  rcases (mem_cubeSet_iff d x).mp hx i with hi | hi
  · rw [decide_eq_false (by rw [hi]; exact not_lt.mpr hpos.le)]; simp [hi]
  · rw [decide_eq_true (by rw [hi]; linarith)]; simp [hi]

/-- Range characterization: `Set.range (cubeVertex d hd) = cubeSet d`. -/
theorem range_cubeVertex (d : ℕ) (hd : 1 ≤ d) :
    Set.range (cubeVertex d hd) = cubeSet d := by
  ext x
  exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ cubeVertex_mem_cubeSet d hd s,
    fun hx ↦ ⟨fun i ↦ decide ((x : VecD d) i < 0), cubeVertex_eq_of_mem_cubeSet hd hx⟩⟩

/-- Negating `cubeVertex` complements every sign bit. -/
theorem cubeVertex_neg (d : ℕ) (hd : 1 ≤ d) (s : Fin ((d - 1) + 1) → Bool) :
    -cubeVertex d hd s = cubeVertex d hd (fun i ↦ !(s i)) := by
  apply Subtype.ext; apply PiLp.ext; intro i
  rw [coe_neg_sphere, PiLp.neg_apply, cubeVertex_apply, cubeVertex_apply]
  cases s i <;> simp

/-- The regular cross-polytope configuration `ω_{2d}^* = {± e_1, ..., ± e_d}` on `S^{d-1}`
(`main.tex` line 343). -/
def crossPolytopeConfig (d : ℕ) (hd : 1 ≤ d) (j : Fin (2 * d)) : UnitSphere (d - 1) :=
  ⟨if _h : (j : ℕ) < d then
      EuclideanSpace.single (⟨j, by omega⟩ : Fin ((d - 1) + 1)) (1 : ℝ)
    else -EuclideanSpace.single (⟨j - d, by omega⟩ : Fin ((d - 1) + 1)) (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm]; split_ifs <;> simp⟩

/-- Definitional unfolding of `crossPolytopeConfig` at the ambient Euclidean vector level. -/
theorem crossPolytopeConfig_def (d : ℕ) (hd : 1 ≤ d) (j : Fin (2 * d)) :
    (crossPolytopeConfig d hd j : EuclideanSpace ℝ (Fin ((d - 1) + 1))) =
      if _h : (j : ℕ) < d then
        EuclideanSpace.single (⟨j, by omega⟩ : Fin ((d - 1) + 1)) (1 : ℝ)
      else -EuclideanSpace.single (⟨j - d, by omega⟩ : Fin ((d - 1) + 1)) (1 : ℝ) := by rfl

/-- Evaluation of `crossPolytopeConfig` at an index `j < d`. -/
@[simp, grind =]
theorem crossPolytopeConfig_apply_lt (d : ℕ) (hd : 1 ≤ d) {j : Fin (2 * d)}
    (hj : (j : ℕ) < d) :
    (crossPolytopeConfig d hd j : EuclideanSpace ℝ (Fin ((d - 1) + 1))) =
      EuclideanSpace.single ⟨j, by omega⟩ 1 := by
  rw [crossPolytopeConfig_def, dite_eq_left hj]

/-- Evaluation of `crossPolytopeConfig` at an index `d ≤ j`. -/
@[simp, grind =]
theorem crossPolytopeConfig_apply_ge (d : ℕ) (hd : 1 ≤ d) {j : Fin (2 * d)}
    (hj : d ≤ (j : ℕ)) :
    (crossPolytopeConfig d hd j : EuclideanSpace ℝ (Fin ((d - 1) + 1))) =
      -EuclideanSpace.single ⟨j - d, by omega⟩ 1 := by
  rw [crossPolytopeConfig_def, dite_eq_right (not_lt.mpr hj)]

/-- Injectivity of `crossPolytopeConfig`. -/
theorem crossPolytopeConfig_injective (d : ℕ) (hd : 1 ≤ d) :
    Function.Injective (crossPolytopeConfig d hd) := fun j₁ j₂ h ↦ by
  have hvec := congrArg Subtype.val h
  rcases lt_or_ge (j₁ : ℕ) d with h₁ | h₁ <;> rcases lt_or_ge (j₂ : ℕ) d with h₂ | h₂
  · rw [crossPolytopeConfig_apply_lt d hd h₁, crossPolytopeConfig_apply_lt d hd h₂] at hvec
    have hev := congrArg (fun v : VecD d ↦ v ⟨j₁, by omega⟩) hvec
    simp only [PiLp.single_apply, ite_true, Fin.ext_iff] at hev
    split_ifs at hev with hidx
    · exact Fin.ext hidx
    · norm_num at hev
  · rw [crossPolytopeConfig_apply_lt d hd h₁, crossPolytopeConfig_apply_ge d hd h₂] at hvec
    have hev := congrArg (fun v : VecD d ↦ v ⟨j₁, by omega⟩) hvec
    simp only [PiLp.neg_apply, PiLp.single_apply, ite_true] at hev
    split_ifs at hev <;> norm_num at hev
  · rw [crossPolytopeConfig_apply_ge d hd h₁, crossPolytopeConfig_apply_lt d hd h₂] at hvec
    have hev := congrArg (fun v : VecD d ↦ v ⟨j₂, by omega⟩) hvec
    simp only [PiLp.neg_apply, PiLp.single_apply, ite_true] at hev
    split_ifs at hev <;> norm_num at hev
  · rw [crossPolytopeConfig_apply_ge d hd h₁, crossPolytopeConfig_apply_ge d hd h₂] at hvec
    have hev := congrArg (fun v : VecD d ↦ v ⟨j₁ - d, by omega⟩) hvec
    simp only [PiLp.neg_apply, PiLp.single_apply, ite_true, Fin.ext_iff] at hev
    split_ifs at hev with hidx
    · exact Fin.ext (by omega)
    · norm_num at hev

/-- Characterization of `Set.range (crossPolytopeConfig d hd)` as signed basis vectors `± e_i`. -/
theorem mem_range_crossPolytopeConfig_iff (d : ℕ) (hd : 1 ≤ d) (x : UnitSphere (d - 1)) :
    x ∈ Set.range (crossPolytopeConfig d hd) ↔
      ∃ i : Fin ((d - 1) + 1),
        (x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) = EuclideanSpace.single i 1 ∨
          (x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) = -EuclideanSpace.single i 1 := by
  constructor
  · rintro ⟨j, rfl⟩
    rcases lt_or_ge (j : ℕ) d with hj | hj
    · exact ⟨⟨j, by omega⟩, Or.inl (crossPolytopeConfig_apply_lt d hd hj)⟩
    · exact ⟨⟨j - d, by omega⟩, Or.inr (crossPolytopeConfig_apply_ge d hd hj)⟩
  · rintro ⟨i, hi | hi⟩ <;> have hi' := i.isLt
    · refine ⟨⟨i.1, by omega⟩, Subtype.ext ?_⟩
      rw [crossPolytopeConfig_apply_lt d hd (by dsimp; omega), hi]
    · refine ⟨⟨i.1 + d, by omega⟩, Subtype.ext ?_⟩
      rw [crossPolytopeConfig_apply_ge d hd (by dsimp; omega), hi]
      congr 2; ext; simp

/-- A unit vector supported on a single coordinate `i` lies in the regular cross-polytope. -/
theorem mem_range_crossPolytopeConfig_of_unique_nonzero {d : ℕ} (hd : 1 ≤ d)
    {x : UnitSphere (d - 1)} {i : Fin ((d - 1) + 1)}
    (hz : ∀ k : Fin ((d - 1) + 1), k ≠ i →
      (x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) k = 0) :
    x ∈ Set.range (crossPolytopeConfig d hd) := by
  have hsum := unitSphere_sum_sq_eq_one x
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by rw [hz k hk, zero_pow two_ne_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hsum
  rw [mem_range_crossPolytopeConfig_iff]
  rcases sq_eq_one_iff.mp hsum with hi | hi
  · exact ⟨i, Or.inl (PiLp.ext fun k ↦ by by_cases hk : k = i <;> simp [hk, hi, hz])⟩
  · exact ⟨i, Or.inr (PiLp.ext fun k ↦ by by_cases hk : k = i <;> simp [hk, hi, hz])⟩

private def bitsToNat : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => Nat.bit (f 0) (bitsToNat (fun i ↦ f i.succ))

private theorem bitsToNat_lt : ∀ {n : ℕ} (f : Fin n → Bool), bitsToNat f < 2 ^ n
  | 0, _ => by simp [bitsToNat]
  | n + 1, f => by
    have ih := bitsToNat_lt (fun i : Fin n ↦ f i.succ)
    rw [bitsToNat, Nat.bit_val]; cases f 0 <;> simp [pow_succ'] <;> omega

private theorem testBit_bitsToNat :
    ∀ {n : ℕ} (f : Fin n → Bool) (i : Fin n), (bitsToNat f).testBit i.1 = f i
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · simp [bitsToNat]
    · intro j; simp [bitsToNat, Nat.testBit_bit_succ, testBit_bitsToNat]

private theorem testBit_fin_injective {n : ℕ} {k₁ k₂ : Fin (2 ^ n)}
    (h : ∀ i : Fin n, k₁.1.testBit i.1 = k₂.1.testBit i.1) : k₁ = k₂ := by
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro m
  by_cases hm : m < n
  · exact h ⟨m, hm⟩
  · have hk₁ : k₁.1 < 2 ^ m :=
      lt_of_lt_of_le k₁.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hk₂ : k₂.1 < 2 ^ m :=
      lt_of_lt_of_le k₂.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_eq_false_of_lt hk₁, Nat.testBit_eq_false_of_lt hk₂]

private theorem card_filter_lastCases {n : ℕ} (b₀ : Bool) (b : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦ Fin.lastCases b₀ b i = true).card =
      (Finset.univ.filter fun i : Fin n ↦ b i = true).card + if b₀ = true then 1 else 0 := by
  simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
    Fin.lastCases_last]

/-- The `$d$-demicube` configuration `\overline{\omega}^d` (`main.tex` line 348): the
`2^{d-1}` points of `cubeSet d` with an even number of negative coordinates. -/
def demicubeConfig (d : ℕ) (hd : 1 ≤ d) (k : Fin (2 ^ (d - 1))) : UnitSphere (d - 1) :=
  let b : Fin (d - 1) → Bool := fun i ↦ k.1.testBit i.1
  let oddPrefix : Bool :=
    decide (Odd (Finset.univ.filter fun i : Fin (d - 1) ↦ b i = true).card)
  cubeVertex d hd (Fin.lastCases oddPrefix b)

/-- Definitional unfolding of `demicubeConfig`. -/
theorem demicubeConfig_def (d : ℕ) (hd : 1 ≤ d) (k : Fin (2 ^ (d - 1))) :
    demicubeConfig d hd k =
      cubeVertex d hd (Fin.lastCases
        (decide (Odd (Finset.univ.filter fun i : Fin (d - 1) ↦ k.1.testBit i.1 = true).card))
        (fun i : Fin (d - 1) ↦ k.1.testBit i.1)) := by rfl

/-- The `antidemicube` configuration `\widetilde{\omega}^d` (`main.tex` line 348): the
`2^{d-1}` points of `cubeSet d` with an odd number of negative coordinates. -/
def antidemicubeConfig (d : ℕ) (hd : 1 ≤ d) (k : Fin (2 ^ (d - 1))) : UnitSphere (d - 1) :=
  let b : Fin (d - 1) → Bool := fun i ↦ k.1.testBit i.1
  let evenPrefix : Bool :=
    decide (Even (Finset.univ.filter fun i : Fin (d - 1) ↦ b i = true).card)
  cubeVertex d hd (Fin.lastCases evenPrefix b)

/-- Definitional unfolding of `antidemicubeConfig`. -/
theorem antidemicubeConfig_def (d : ℕ) (hd : 1 ≤ d) (k : Fin (2 ^ (d - 1))) :
    antidemicubeConfig d hd k =
      cubeVertex d hd (Fin.lastCases
        (decide (Even (Finset.univ.filter fun i : Fin (d - 1) ↦ k.1.testBit i.1 = true).card))
        (fun i : Fin (d - 1) ↦ k.1.testBit i.1)) := by rfl

/-- Every point of `demicubeConfig` belongs to `cubeSet`. -/
theorem demicubeConfig_mem_cubeSet (d : ℕ) (hd : 1 ≤ d) (k : Fin (2 ^ (d - 1))) :
    demicubeConfig d hd k ∈ cubeSet d := by
  rw [demicubeConfig_def]; exact cubeVertex_mem_cubeSet d hd _

/-- Every point of `antidemicubeConfig` belongs to `cubeSet`. -/
theorem antidemicubeConfig_mem_cubeSet (d : ℕ) (hd : 1 ≤ d) (k : Fin (2 ^ (d - 1))) :
    antidemicubeConfig d hd k ∈ cubeSet d := by
  rw [antidemicubeConfig_def]; exact cubeVertex_mem_cubeSet d hd _

/-- Every point of `demicubeConfig` has an even number of negative coordinates. -/
theorem demicubeConfig_even_neg (d : ℕ) (hd : 1 ≤ d) (k : Fin (2 ^ (d - 1))) :
    Even (Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦
      (demicubeConfig d hd k : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i < 0)).card := by
  rw [demicubeConfig_def]; simp_rw [cubeVertex_lt_zero_iff]; rw [card_filter_lastCases]
  set c := (Finset.univ.filter fun i : Fin (d - 1) ↦ k.1.testBit i.1 = true).card
  by_cases hc : Even c
  · simpa [decide_eq_false (Nat.not_odd_iff_even.mpr hc)] using hc
  · have hodd := Nat.not_even_iff_odd.mp hc
    simpa [decide_eq_true hodd] using hodd.add_odd odd_one

/-- Every point of `antidemicubeConfig` has an odd number of negative coordinates. -/
theorem antidemicubeConfig_odd_neg (d : ℕ) (hd : 1 ≤ d) (k : Fin (2 ^ (d - 1))) :
    Odd (Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦
      (antidemicubeConfig d hd k : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i < 0)).card := by
  rw [antidemicubeConfig_def]; simp_rw [cubeVertex_lt_zero_iff]; rw [card_filter_lastCases]
  set c := (Finset.univ.filter fun i : Fin (d - 1) ↦ k.1.testBit i.1 = true).card
  by_cases hc : Even c
  · simpa [decide_eq_true hc] using hc.add_odd odd_one
  · simpa [decide_eq_false hc] using Nat.not_even_iff_odd.mp hc

/-- Injectivity of `demicubeConfig`. -/
theorem demicubeConfig_injective (d : ℕ) (hd : 1 ≤ d) :
    Function.Injective (demicubeConfig d hd) := fun _ _ h ↦ by
  rw [demicubeConfig_def, demicubeConfig_def] at h
  have hs := cubeVertex_injective d hd h
  refine testBit_fin_injective fun i ↦ ?_
  simpa only [Fin.lastCases_castSucc] using congrFun hs i.castSucc

/-- Injectivity of `antidemicubeConfig`. -/
theorem antidemicubeConfig_injective (d : ℕ) (hd : 1 ≤ d) :
    Function.Injective (antidemicubeConfig d hd) := fun _ _ h ↦ by
  rw [antidemicubeConfig_def, antidemicubeConfig_def] at h
  have hs := cubeVertex_injective d hd h
  refine testBit_fin_injective fun i ↦ ?_
  simpa only [Fin.lastCases_castSucc] using congrFun hs i.castSucc

private theorem card_filter_lt_zero_split {d : ℕ} (x : UnitSphere (d - 1)) :
    (Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦ (x : VecD d) i < 0)).card =
      (Finset.univ.filter (fun i : Fin (d - 1) ↦
        decide ((x : VecD d) i.castSucc < 0) = true)).card +
        if (x : VecD d) (Fin.last (d - 1)) < 0 then 1 else 0 := by
  simp only [Finset.card_filter, Fin.sum_univ_castSucc, decide_eq_true_eq]

private theorem cubeVertex_lastCases_of_mem_cubeSet {d : ℕ} (hd : 1 ≤ d)
    {x : UnitSphere (d - 1)} (hx : x ∈ cubeSet d) {b₀ : Bool}
    (hb₀ : b₀ = decide ((x : VecD d) (Fin.last (d - 1)) < 0)) :
    cubeVertex d hd (Fin.lastCases b₀ (fun i : Fin (d - 1) ↦
      decide ((x : VecD d) i.castSucc < 0))) = x := by
  rw [hb₀]
  conv_rhs => rw [← cubeVertex_eq_of_mem_cubeSet hd hx]
  congr 1; ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Exact set characterization of the $d$-demicube: all cube vertices with an even number of
negative coordinates (`main.tex` line 348). -/
theorem range_demicubeConfig (d : ℕ) (hd : 1 ≤ d) :
    Set.range (demicubeConfig d hd) =
      {x ∈ cubeSet d |
        Even (Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦
          (x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i < 0)).card} := by
  ext x
  refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ ⟨demicubeConfig_mem_cubeSet d hd k, demicubeConfig_even_neg d hd k⟩,
    fun ⟨hx_cube, hx_even⟩ ↦ ?_⟩
  let b : Fin (d - 1) → Bool := fun i ↦ decide ((x : VecD d) i.castSucc < 0)
  refine ⟨⟨bitsToNat b, bitsToNat_lt b⟩, ?_⟩
  rw [demicubeConfig_def]; simp_rw [testBit_bitsToNat]
  rw [card_filter_lt_zero_split x] at hx_even
  refine cubeVertex_lastCases_of_mem_cubeSet hd hx_cube ?_
  by_cases hl : (x : VecD d) (Fin.last (d - 1)) < 0
  · simp only [hl, ↓reduceIte] at hx_even
    rw [decide_eq_true hl, decide_eq_true (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hx_even))]
  · simp only [hl, ↓reduceIte, add_zero] at hx_even
    rw [decide_eq_false hl, decide_eq_false (Nat.not_odd_iff_even.mpr hx_even)]

/-- Exact set characterization of the antidemicube `\widetilde{\omega}^d` (`main.tex` line 348):
all cube vertices with an odd number of negative coordinates. -/
theorem range_antidemicubeConfig (d : ℕ) (hd : 1 ≤ d) :
    Set.range (antidemicubeConfig d hd) =
      {x ∈ cubeSet d |
        Odd (Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦
          (x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i < 0)).card} := by
  ext x
  refine ⟨fun ⟨k, hk⟩ ↦
      hk ▸ ⟨antidemicubeConfig_mem_cubeSet d hd k, antidemicubeConfig_odd_neg d hd k⟩,
    fun ⟨hx_cube, hx_odd⟩ ↦ ?_⟩
  let b : Fin (d - 1) → Bool := fun i ↦ decide ((x : VecD d) i.castSucc < 0)
  refine ⟨⟨bitsToNat b, bitsToNat_lt b⟩, ?_⟩
  rw [antidemicubeConfig_def]; simp_rw [testBit_bitsToNat]
  rw [card_filter_lt_zero_split x] at hx_odd
  refine cubeVertex_lastCases_of_mem_cubeSet hd hx_cube ?_
  by_cases hl : (x : VecD d) (Fin.last (d - 1)) < 0
  · simp only [hl, ↓reduceIte] at hx_odd
    rw [decide_eq_true hl, decide_eq_true (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hx_odd))]
  · simp only [hl, ↓reduceIte, add_zero] at hx_odd
    rw [decide_eq_false hl, decide_eq_false (Nat.not_even_iff_odd.mpr hx_odd)]

/-- The $d$-demicube and antidemicube partition `cubeSet d`:
`\overline{\omega}^d ∪ \widetilde{\omega}^d = U_d` (`main.tex` line 348). -/
theorem range_demicubeConfig_union_antidemicubeConfig (d : ℕ) (hd : 1 ≤ d) :
    Set.range (demicubeConfig d hd) ∪ Set.range (antidemicubeConfig d hd) = cubeSet d := by
  rw [range_demicubeConfig, range_antidemicubeConfig]
  ext x; simp only [Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hx ↦ (Nat.even_or_odd _).elim (fun he ↦ Or.inl ⟨hx, he⟩) (fun ho ↦ Or.inr ⟨hx, ho⟩)⟩

/-- The $d$-demicube and antidemicube are disjoint (`main.tex` line 348). -/
theorem disjoint_range_demicubeConfig_antidemicubeConfig (d : ℕ) (hd : 1 ≤ d) :
    Disjoint (Set.range (demicubeConfig d hd)) (Set.range (antidemicubeConfig d hd)) := by
  rw [Set.disjoint_left, range_demicubeConfig, range_antidemicubeConfig]
  rintro x ⟨_, he⟩ ⟨_, ho⟩; exact Nat.not_odd_iff_even.mpr he ho

private theorem card_filter_neg_neg {d : ℕ} (hd : 1 ≤ d) {x : UnitSphere (d - 1)}
    (hx : x ∈ cubeSet d) :
    (Finset.univ.filter
      (fun i : Fin ((d - 1) + 1) ↦ ((-x : UnitSphere (d - 1)) : VecD d) i < 0)).card +
      (Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦ (x : VecD d) i < 0)).card = d := by
  have hpos := inv_sqrt_pos hd
  have hdisj : ∀ i : Fin ((d - 1) + 1),
      ((-x : UnitSphere (d - 1)) : VecD d) i < 0 ↔ ¬ ((x : VecD d) i < 0) := fun i ↦ by
    rw [coe_neg_sphere, PiLp.neg_apply]
    rcases (mem_cubeSet_iff d x).mp hx i with hi | hi <;> rw [hi] <;>
      constructor <;> intro <;> linarith
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin ((d - 1) + 1)))) (p := fun i ↦ (x : VecD d) i < 0)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hcard_eq :
      (Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦
        ((-x : UnitSphere (d - 1)) : VecD d) i < 0)).card =
      (Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦ ¬ (x : VecD d) i < 0)).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hdisj i
  rw [hcard_eq]; omega

/-- For odd `d`, `- \overline{\omega}^d = \widetilde{\omega}^d` (`main.tex` line 348). -/
theorem neg_image_range_demicubeConfig_of_odd {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) :
    Neg.neg '' Set.range (demicubeConfig d hd) = Set.range (antidemicubeConfig d hd) := by
  rw [range_demicubeConfig, range_antidemicubeConfig]
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx_cube, hx_even⟩, rfl⟩
    refine ⟨(neg_mem_cubeSet_iff x).mpr hx_cube, ?_⟩
    have hsum := card_filter_neg_neg hd hx_cube
    rw [Nat.even_iff] at hx_even; rw [Nat.odd_iff] at hodd ⊢; omega
  · rintro ⟨hy_cube, hy_odd⟩
    refine ⟨-y, ⟨(neg_mem_cubeSet_iff y).mpr hy_cube, ?_⟩, neg_neg y⟩
    have hsum := card_filter_neg_neg hd hy_cube
    rw [Nat.odd_iff] at hy_odd hodd; rw [Nat.even_iff]; omega

/-- For odd `d`, `\overline{\omega}^d` contains no antipodal pairs (`main.tex` line 348). -/
theorem demicubeConfig_no_antipodal_of_odd {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d)
    (k₁ k₂ : Fin (2 ^ (d - 1))) :
    demicubeConfig d hd k₁ ≠ -demicubeConfig d hd k₂ := by
  intro h
  have hmem : demicubeConfig d hd k₁ ∈ Set.range (antidemicubeConfig d hd) := by
    rw [← neg_image_range_demicubeConfig_of_odd hd hodd]
    exact ⟨demicubeConfig d hd k₂, ⟨k₂, rfl⟩, h.symm⟩
  exact Set.disjoint_left.mp (disjoint_range_demicubeConfig_antidemicubeConfig d hd)
    ⟨k₁, rfl⟩ hmem

/-- For even `d`, `\overline{\omega}^d` is antipodal (`main.tex` line 348). -/
theorem neg_mem_range_demicubeConfig_of_even {d : ℕ} (hd : 1 ≤ d) (heven : Even d)
    (k : Fin (2 ^ (d - 1))) :
    -demicubeConfig d hd k ∈ Set.range (demicubeConfig d hd) := by
  rw [range_demicubeConfig]
  have hx_cube := demicubeConfig_mem_cubeSet d hd k
  refine ⟨(neg_mem_cubeSet_iff _).mpr hx_cube, ?_⟩
  have hsum := card_filter_neg_neg hd hx_cube
  have hx_even := demicubeConfig_even_neg d hd k
  rw [Nat.even_iff] at heven hx_even ⊢; omega

/-- For even `d`, `- \overline{\omega}^d = \overline{\omega}^d` (`main.tex` line 348). -/
theorem neg_image_range_demicubeConfig_of_even {d : ℕ} (hd : 1 ≤ d) (heven : Even d) :
    Neg.neg '' Set.range (demicubeConfig d hd) = Set.range (demicubeConfig d hd) := by
  ext y; constructor
  · rintro ⟨x, ⟨k, rfl⟩, rfl⟩; exact neg_mem_range_demicubeConfig_of_even hd heven k
  · rintro ⟨k, rfl⟩
    exact ⟨-demicubeConfig d hd k, neg_mem_range_demicubeConfig_of_even hd heven k, neg_neg _⟩

/-! ### 2. Duality Between Cross-Polytope and Cube (`main.tex:343`) -/

/-- Inner product of a unit vector with a positive basis point of `crossPolytopeConfig`. -/
theorem inner_crossPolytopeConfig_lt {d : ℕ} (hd : 1 ≤ d) {j : Fin (2 * d)}
    (hj : (j : ℕ) < d) (x : UnitSphere (d - 1)) :
    ⟪(x : EuclideanSpace ℝ (Fin ((d - 1) + 1))),
      (crossPolytopeConfig d hd j : EuclideanSpace ℝ (Fin ((d - 1) + 1)))⟫ =
      (x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) ⟨j, by omega⟩ := by
  rw [crossPolytopeConfig_apply_lt d hd hj, inner_single_one_right]

/-- Inner product of a unit vector with a negative basis point of `crossPolytopeConfig`. -/
theorem inner_crossPolytopeConfig_ge {d : ℕ} (hd : 1 ≤ d) {j : Fin (2 * d)}
    (hj : d ≤ (j : ℕ)) (x : UnitSphere (d - 1)) :
    ⟪(x : EuclideanSpace ℝ (Fin ((d - 1) + 1))),
      (crossPolytopeConfig d hd j : EuclideanSpace ℝ (Fin ((d - 1) + 1)))⟫ =
      -(x : EuclideanSpace ℝ (Fin ((d - 1) + 1))) ⟨j - d, by omega⟩ := by
  rw [crossPolytopeConfig_apply_ge d hd hj, inner_neg_right, inner_single_one_right]

/-- For `2 ≤ d`, `D_2(ω_{2d}^*) = U_d` (`main.tex` line 343). -/
theorem dualConfig_crossPolytopeConfig {d : ℕ} (hd : 2 ≤ d) :
    dualConfig 2 (crossPolytopeConfig d (by omega)) = cubeSet d := by
  have hd1 : 1 ≤ d := by omega
  ext x; rw [mem_dualConfig_iff, mem_cubeSet_iff_abs hd1]
  constructor
  · intro hcard
    have hnz : ∀ i : Fin ((d - 1) + 1), (x : VecD d) i ≠ 0 := fun i hi0 ↦ by
      have hi' := i.isLt; obtain ⟨j, hj0⟩ := exists_coord_ne_zero x; have hj' := j.isLt
      have hm0 : (0 : ℝ) ∈ dotSet (crossPolytopeConfig d hd1) x := (mem_dotSet_iff _ _ _).mpr
        ⟨⟨i.1, by omega⟩, by
          rw [inner_crossPolytopeConfig_lt hd1 (by dsimp; omega)]; exact hi0⟩
      have hmp : (x : VecD d) j ∈ dotSet (crossPolytopeConfig d hd1) x :=
        (mem_dotSet_iff _ _ _).mpr
          ⟨⟨j.1, by omega⟩, inner_crossPolytopeConfig_lt hd1 (by dsimp; omega) x⟩
      have hmn : -(x : VecD d) j ∈ dotSet (crossPolytopeConfig d hd1) x :=
        (mem_dotSet_iff _ _ _).mpr ⟨⟨j.1 + d, by omega⟩, by
          rw [inner_crossPolytopeConfig_ge hd1 (by dsimp; omega)]
          exact congrArg (fun k ↦ -(x : VecD d) k) (Fin.ext (Nat.add_sub_cancel j.1 d))⟩
      rcases lt_or_gt_of_ne hj0 with hlt | hgt
      · exact encard_ge_three_of_lt hmp hm0 hmn hlt (by linarith) hcard
      · exact encard_ge_three_of_lt hmn hm0 hmp (by linarith) hgt hcard
    let i₀ : Fin ((d - 1) + 1) := ⟨0, by omega⟩
    have hdot_eq :
        dotSet (crossPolytopeConfig d hd1) x = {(x : VecD d) i₀, -(x : VecD d) i₀} := by
      have hsub : ({(x : VecD d) i₀, -(x : VecD d) i₀} : Set ℝ) ⊆
          dotSet (crossPolytopeConfig d hd1) x := by
        rintro t (rfl | rfl)
        · exact (mem_dotSet_iff _ _ _).mpr
            ⟨⟨0, by omega⟩, inner_crossPolytopeConfig_lt hd1 (by dsimp; omega) x⟩
        · exact (mem_dotSet_iff _ _ _).mpr ⟨⟨d, by omega⟩, by
            rw [inner_crossPolytopeConfig_ge hd1 (by dsimp; omega)]
            exact congrArg (fun k ↦ -(x : VecD d) k) (Fin.ext (Nat.sub_self d))⟩
      have hne : (x : VecD d) i₀ ≠ -(x : VecD d) i₀ := fun heq ↦ hnz i₀ (by linarith)
      exact (Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) hsub
        (hcard.trans_eq (Set.encard_pair hne).symm)).symm
    have habs : ∀ i : Fin ((d - 1) + 1), |(x : VecD d) i| = |(x : VecD d) i₀| := fun i ↦ by
      have hi' := i.isLt
      have hmem : (x : VecD d) i ∈ dotSet (crossPolytopeConfig d hd1) x :=
        (mem_dotSet_iff _ _ _).mpr
          ⟨⟨i.1, by omega⟩, inner_crossPolytopeConfig_lt hd1 (by dsimp; omega) x⟩
      rw [hdot_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h <;> simp [h, abs_neg]
    have hsum := unitSphere_sum_sq_eq_one x
    have hsq_eq : ∀ i : Fin ((d - 1) + 1), (x : VecD d) i ^ 2 = (x : VecD d) i₀ ^ 2 := fun i ↦ by
      rw [← sq_abs, habs i, sq_abs]
    simp_rw [hsq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      cast_dim_eq hd1] at hsum
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hsq0 : |(x : VecD d) i₀| ^ 2 = (1 / Real.sqrt d) ^ 2 := by
      rw [sq_abs, div_pow, one_pow, Real.sq_sqrt hd_pos.le, one_div]
      exact eq_inv_of_mul_eq_one_right hsum
    have habs0 : |(x : VecD d) i₀| = 1 / Real.sqrt d := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq0 with h | h
      · exact h
      · linarith [abs_nonneg ((x : VecD d) i₀), inv_sqrt_pos hd1]
    intro i; rw [habs i, habs0]
  · intro habs
    refine encard_le_two_of_subset_pair (a := -(1 / Real.sqrt d)) (b := 1 / Real.sqrt d) ?_
    rintro t ht; rw [mem_dotSet_iff] at ht; rcases ht with ⟨j, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases lt_or_ge (j : ℕ) d with hj | hj
    · rw [inner_crossPolytopeConfig_lt hd1 hj]
      rcases abs_eq (inv_sqrt_pos hd1).le |>.mp (habs ⟨j, by omega⟩) with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rw [inner_crossPolytopeConfig_ge hd1 hj]
      rcases abs_eq (inv_sqrt_pos hd1).le |>.mp (habs ⟨(j : ℕ) - d, by omega⟩) with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

/-- For `2 ≤ d`, `D_2(U_d) = ω_{2d}^*` (`main.tex` line 343). -/
theorem dualConfigSet_cubeSet {d : ℕ} (hd : 2 ≤ d) :
    dualConfigSet 2 (cubeSet d) = Set.range (crossPolytopeConfig d (by omega)) := by
  have hd1 : 1 ≤ d := by omega
  ext x; rw [mem_dualConfigSet_iff]
  constructor
  · intro hcard
    let S_nz := Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦ (x : VecD d) i ≠ 0)
    have hcard_le1 : S_nz.card ≤ 1 := by
      by_contra! hlt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hlt
      have hxi : (x : VecD d) i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hxj : (x : VecD d) j ≠ 0 := (Finset.mem_filter.mp hj).2
      let sMake : Bool → Bool → (Fin ((d - 1) + 1) → Bool) := fun a b m ↦
        if m = i then a else if m = j then b else decide ((x : VecD d) m < 0)
      let R := ∑ m ∈ (Finset.univ.erase i).erase j, |(x : VecD d) m|
      have hdot_s : ∀ a b : Bool,
          ⟪(x : VecD d), (cubeVertex d hd1 (sMake a b) : VecD d)⟫ =
            ((if a then -(1 : ℝ) else 1) * (x : VecD d) i +
              (if b then -(1 : ℝ) else 1) * (x : VecD d) j + R) / Real.sqrt d := by
        intro a b
        rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        simp only [RCLike.inner_apply, conj_trivial, mul_comm _ ((x : VecD d) _),
          cubeVertex_apply, sMake, ite_true, hij.symm, ite_false]
        rw [mul_sign_inv_sqrt, mul_sign_inv_sqrt]
        have hrest : ∑ m ∈ (Finset.univ.erase i).erase j,
            (x : VecD d) m * (if (if m = i then a else if m = j then b else
              decide ((x : VecD d) m < 0)) = true then -(1 / Real.sqrt d) else 1 / Real.sqrt d) =
            R / Real.sqrt d := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
          have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          simp only [hmi, hmj, ite_false]; rw [mul_sign_inv_sqrt, sign_mul_decide_neg]
        rw [hrest]; ring
      have hmem : ∀ a b : Bool,
          ⟪(x : VecD d), (cubeVertex d hd1 (sMake a b) : VecD d)⟫ ∈
            dotSetOn (cubeSet d) x := fun a b ↦
        (mem_dotSetOn_iff _ _ _).mpr ⟨_, cubeVertex_mem_cubeSet d hd1 _, rfl⟩
      have h1 := hmem (!decide ((x : VecD d) i < 0)) (!decide ((x : VecD d) j < 0))
      have h2 := hmem (decide ((x : VecD d) i < 0)) (!decide ((x : VecD d) j < 0))
      have h3 := hmem (decide ((x : VecD d) i < 0)) (decide ((x : VecD d) j < 0))
      simp only [hdot_s, sign_mul_decide_neg, sign_mul_not_decide_neg] at h1 h2 h3
      have hsqd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1)
      have hlt1 : (-|(x : VecD d) i| + -|(x : VecD d) j| + R) / Real.sqrt d <
          (|(x : VecD d) i| + -|(x : VecD d) j| + R) / Real.sqrt d := by
        gcongr; linarith [abs_pos.mpr hxi]
      have hlt2 : (|(x : VecD d) i| + -|(x : VecD d) j| + R) / Real.sqrt d <
          (|(x : VecD d) i| + |(x : VecD d) j| + R) / Real.sqrt d := by
        gcongr; linarith [abs_pos.mpr hxj]
      exact encard_ge_three_of_lt h1 h2 h3 hlt1 hlt2 hcard
    have hcard_pos : 0 < S_nz.card := by
      obtain ⟨i, hi⟩ := exists_coord_ne_zero x
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (le_antisymm hcard_le1 hcard_pos)
    refine mem_range_crossPolytopeConfig_of_unique_nonzero hd1 (i := i) fun k hk ↦ ?_
    by_contra hkne
    have hmem : k ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkne⟩
    rw [hi, Finset.mem_singleton] at hmem; exact hk hmem
  · rintro hx; rw [mem_range_crossPolytopeConfig_iff] at hx
    rcases hx with ⟨i, hi | hi⟩ <;>
      refine encard_le_two_of_subset_pair (a := -(1 / Real.sqrt d)) (b := 1 / Real.sqrt d)
        fun t ht ↦ ?_ <;>
      (rw [mem_dotSetOn_iff] at ht; rcases ht with ⟨y, hy, rfl⟩
       simp only [Set.mem_insert_iff, Set.mem_singleton_iff])
    · rw [hi, inner_single_one_left]
      exact ((mem_cubeSet_iff d y).mp hy i).symm
    · rw [hi, inner_neg_left, inner_single_one_left]
      rcases (mem_cubeSet_iff d y).mp hy i with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

end Papers.arxiv_2301_06623

end
