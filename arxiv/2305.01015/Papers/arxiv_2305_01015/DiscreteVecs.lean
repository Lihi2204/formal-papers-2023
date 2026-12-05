module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.Model
public import Papers.arxiv_2305_01015.ContinuousReduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Path Vectors (Lemma 3), Positive-Ray Directions, and Segment-Box Tests

This module establishes the combinatorial and geometric foundations for discrete-time collision
detection on trees (`arXiv:2305.01015`, Section 3.1, Lemma 3 and Theorem 4):

* `natCbrt`, `uniquePathVecs_card_le`, `lemma3_unique_path_vecs`: **Lemma 3** (`main.tex:320-325`)
  — along any tree path, `Vec(v, w)` has at most `13 * n^(2/3)` unique vectors (`≤ (2B+1)²` under
  `CouplingSizeLe B`);
* `posDirOf`, `posMultOf`: primitive positive-ray direction and multiplier of a nonzero integer
  vector, giving at most `13 * (natCbrt n)²` directions in general, `(2B+1)²` under
  `CouplingSizeLe B`, and `4` under `CouplingAxisAligned`;
* `segHitsUnitSquare`, `segHitsUnitSquare_iff`: exact `O(1)` integer decision procedure for whether
  the segment `q + [0, S_max] • d` intersects the open unit box `(-1, 1) × (-1, 1)`.
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### Integer cube root and Lemma 3 (`O(n^(2/3))` unique path vectors) -/

/-- Auxiliary bounded downward search for the floor integer cube root. -/
@[expose] def natCbrtAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if (fuel + 1) ^ 3 ≤ n then fuel + 1 else natCbrtAux fuel n

/-- Floor integer cube root `⌊n^(1/3)⌋`. -/
@[expose] def natCbrt (n : ℕ) : ℕ :=
  natCbrtAux n n

private theorem natCbrtAux_spec : ∀ fuel n : ℕ, n < (fuel + 1) ^ 3 →
    (natCbrtAux fuel n) ^ 3 ≤ n ∧ n < (natCbrtAux fuel n + 1) ^ 3
  | 0, n, hn => by simp [natCbrtAux]; omega
  | fuel + 1, n, hn => by
    unfold natCbrtAux
    split_ifs with h
    · exact ⟨h, hn⟩
    · exact natCbrtAux_spec fuel n (by omega)

/-- `natCbrt n` satisfies `(natCbrt n)³ ≤ n < (natCbrt n + 1)³`. -/
theorem natCbrt_spec (n : ℕ) : (natCbrt n) ^ 3 ≤ n ∧ n < (natCbrt n + 1) ^ 3 := by
  unfold natCbrt
  apply natCbrtAux_spec
  have h1 : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
  omega

/-- Every positive integer has `1 ≤ natCbrt n`. -/
theorem natCbrt_pos_of_pos {n : ℕ} (hn : 0 < n) : 1 ≤ natCbrt n := by
  have h := (natCbrt_spec n).2
  by_contra hlt
  have h0 : natCbrt n = 0 := by omega
  rw [h0] at h
  omega

/-- Real comparison `(natCbrt n : ℝ)² ≤ (n : ℝ)^(2/3)`. -/
theorem natCbrt_sq_le_rpow (n : ℕ) : ((natCbrt n : ℝ) ^ 2) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have h3 : ((natCbrt n : ℝ) ^ (3 : ℕ)) ≤ (n : ℝ) := by
    have := (natCbrt_spec n).1
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ (natCbrt n : ℝ) := Nat.cast_nonneg _
  have h3' : ((natCbrt n : ℝ) ^ (3 : ℝ)) ≤ (n : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h3
  have hpow : ((natCbrt n : ℝ) ^ (3 : ℝ)) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h3' (by norm_num)
  rw [← Real.rpow_mul h0] at hpow
  have h2 : (3 : ℝ) * ((2 : ℝ) / 3) = 2 := by norm_num
  rw [h2, Real.rpow_two] at hpow
  exact hpow

/-- Integer bound for **Lemma 3**: the set of unique vectors in `Vec(v, w)` has cardinality at most
`13 * (natCbrt S.n)²`. -/
theorem uniquePathVecs_card_le {S : Shape} (hT : S.IsTree) (ops : OpSystem S) (v w : Fin S.n) :
    (Finset.univ.image (treePathVecs hT ops v w)).card ≤ 13 * (natCbrt S.n) ^ 2 := by
  classical
  set U := Finset.univ.image (treePathVecs hT ops v w)
  set T := natCbrt S.n
  have hT_pos : 1 ≤ T := natCbrt_pos_of_pos S.n_pos
  have hT_cube : S.n < (T + 1) ^ 3 := (natCbrt_spec S.n).2
  by_cases hk : ops.numCouplings = 0
  · have hemp : U = ∅ := by
      ext p
      simp only [U, Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_exists]
      intro c; exact absurd c.2 (by omega)
    rw [hemp]; simp
  have hk_pos : 0 < ops.numCouplings := Nat.pos_of_ne_zero hk
  set U_small := U.filter (fun p => p.1.natAbs ≤ T ∧ p.2.natAbs ≤ T)
  set U_large := U.filter (fun p => ¬ (p.1.natAbs ≤ T ∧ p.2.natAbs ≤ T))
  have hsplit : U.card = U_small.card + U_large.card :=
    (Finset.card_filter_add_card_filter_not (s := U)
      (p := fun p => p.1.natAbs ≤ T ∧ p.2.natAbs ≤ T)).symm
  have hsmall_sub : U_small ⊆
      Finset.Icc (-(T : ℤ)) (T : ℤ) ×ˢ Finset.Icc (-(T : ℤ)) (T : ℤ) := by
    intro p hp
    simp only [U_small, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hsmall_card : U_small.card ≤ (2 * T + 1) ^ 2 := by
    have h1 := Finset.card_le_card hsmall_sub
    rw [Finset.card_product, Int.card_Icc] at h1
    have h2 : ((T : ℤ) + 1 - -(T : ℤ)).toNat = 2 * T + 1 := by omega
    rw [h2] at h1
    simpa [sq] using h1
  have hsum_vecs : ∑ c : Fin ops.numCouplings, l1Norm (treePathVecs hT ops v w c) ≤ S.n - 1 :=
    le_trans (sum_l1Norm_walkCouplingDelta_le_length ops (S.treePath hT v w))
      (isPath_length_le_n_sub_one (S.treePath_isPath hT v w))
  have hex : ∀ p : GridPos, p ∈ U_large → ∃ c, treePathVecs hT ops v w c = p := by
    intro p hp
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hp).1 with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  let f : GridPos → Fin ops.numCouplings := fun p =>
    if h : p ∈ U_large then (hex p h).choose else ⟨0, hk_pos⟩
  have hf_eq : ∀ p ∈ U_large, treePathVecs hT ops v w (f p) = p := fun p hp => by
    simp only [f, dite_eq_left_of_eq_true (eq_true hp)]
    exact (hex p hp).choose_spec
  have hf_inj : ∀ p ∈ U_large, ∀ q ∈ U_large, f p = f q → p = q := by
    intro p hp q hq hpq
    rw [← hf_eq p hp, ← hf_eq q hq, hpq]
  have hsum_large : U_large.card * (T + 1) ≤ S.n := by
    calc U_large.card * (T + 1)
        = ∑ _p ∈ U_large, (T + 1) := by simp [Finset.sum_const]
      _ ≤ ∑ p ∈ U_large, l1Norm p := by
          apply Finset.sum_le_sum
          intro p hp
          have hnot := (Finset.mem_filter.mp hp).2
          rw [l1Norm_eq]; omega
      _ = ∑ p ∈ U_large, l1Norm (treePathVecs hT ops v w (f p)) :=
          Finset.sum_congr rfl fun p hp => by rw [hf_eq p hp]
      _ = ∑ c ∈ U_large.image f, l1Norm (treePathVecs hT ops v w c) :=
          (Finset.sum_image (f := fun c => l1Norm (treePathVecs hT ops v w c)) hf_inj).symm
      _ ≤ ∑ c : Fin ops.numCouplings, l1Norm (treePathVecs hT ops v w c) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ S.n := by omega
  have hlarge_lt : U_large.card < (T + 1) ^ 2 := by
    have hcube : (T + 1) ^ 3 = (T + 1) ^ 2 * (T + 1) := by ring
    have hmul : U_large.card * (T + 1) < (T + 1) ^ 2 * (T + 1) := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hsq1 : (2 * T + 1) ^ 2 ≤ 9 * T ^ 2 := by nlinarith
  have hsq2 : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
  omega

/-- **Lemma 3 (`arXiv:2305.01015`, Section 3.1, lines 320–325)**:
the set `Vec(v, w)` of displacement vectors along a tree path contains `O(n^(2/3))` unique
vectors (explicitly at most `13 * n^(2/3)`). -/
theorem lemma3_unique_path_vecs {S : Shape} (hT : S.IsTree) (ops : OpSystem S) (v w : Fin S.n) :
    ((Finset.univ.image (treePathVecs hT ops v w)).card : ℝ) ≤
      13 * (S.n : ℝ) ^ ((2 : ℝ) / 3) := by
  have h1 : ((Finset.univ.image (treePathVecs hT ops v w)).card : ℝ) ≤
      ((13 * (natCbrt S.n) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (uniquePathVecs_card_le hT ops v w)
  push_cast at h1
  linarith [natCbrt_sq_le_rpow S.n]

/-- Under `CouplingSizeLe B`, `Vec(v, w)` contains at most `(2B + 1)²` unique vectors. -/
theorem uniquePathVecs_card_couplingSizeLe {S : Shape} (hT : S.IsTree) {ops : OpSystem S} {B : ℕ}
    (hB : ops.CouplingSizeLe B) (v w : Fin S.n) :
    (Finset.univ.image (treePathVecs hT ops v w)).card ≤ (2 * B + 1) ^ 2 := by
  classical
  have hsub : Finset.univ.image (treePathVecs hT ops v w) ⊆
      Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨c, _, rfl⟩
    have hl1 := l1Norm_walkCouplingDelta_le_B hB c (S.treePath_isPath hT v w)
    rw [l1Norm_eq] at hl1
    simp only [treePathVecs_apply, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc] at h1
  have h2 : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [h2] at h1
  simpa [sq] using h1

/-! ### Primitive positive-ray directions -/

/-- Primitive positive-ray direction `v / gcd(|v.1|, |v.2|)` of an integer vector `v` (mapping
`(0, 0)` to `(0, 0)`). -/
@[expose] def posDirOf (v : GridPos) : GridPos :=
  let g : ℤ := (Int.gcd v.1 v.2 : ℤ)
  if g = 0 then (0, 0) else (v.1 / g, v.2 / g)

/-- Positive integer multiplier `gcd(|v.1|, |v.2|)` along `posDirOf v`. -/
@[expose] def posMultOf (v : GridPos) : ℕ :=
  Int.gcd v.1 v.2

/-- Every nonzero vector factors as `posMultOf v • posDirOf v` with `posMultOf v > 0`. -/
theorem posDirOf_mul_gcd {v : GridPos} (hv : v ≠ (0, 0)) :
    0 < posMultOf v ∧
      v.1 = (posMultOf v : ℤ) * (posDirOf v).1 ∧
      v.2 = (posMultOf v : ℤ) * (posDirOf v).2 := by
  have hg_ne : Int.gcd v.1 v.2 ≠ 0 := by
    intro h0
    rcases Int.gcd_eq_zero_iff.mp h0 with ⟨h1, h2⟩
    exact hv (Prod.ext h1 h2)
  have hg_pos : 0 < Int.gcd v.1 v.2 := Nat.pos_of_ne_zero hg_ne
  have hg_z : (Int.gcd v.1 v.2 : ℤ) ≠ 0 := by omega
  refine ⟨hg_pos, ?_, ?_⟩
  · simp only [posMultOf, posDirOf, hg_z, ↓reduceIte]
    exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left (a := v.1) (b := v.2))).symm
  · simp only [posMultOf, posDirOf, hg_z, ↓reduceIte]
    exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right (a := v.1) (b := v.2))).symm

/-- `posDirOf v ≠ (0, 0)` whenever `v ≠ (0, 0)`. -/
theorem posDirOf_ne_zero {v : GridPos} (hv : v ≠ (0, 0)) : posDirOf v ≠ (0, 0) := by
  intro h0
  rcases posDirOf_mul_gcd hv with ⟨_, h1, h2⟩
  rw [h0] at h1 h2
  simp only [mul_zero] at h1 h2
  exact hv (Prod.ext h1 h2)

/-- Number of distinct positive-ray directions among nonzero vectors in `Vec(v, w)` is at most
`13 * (natCbrt S.n)²`. -/
theorem posDir_image_card_le_general {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (v w : Fin S.n) :
    (((Finset.univ.image (treePathVecs hT ops v w)).erase (0, 0)).image posDirOf).card ≤
      13 * (natCbrt S.n) ^ 2 := by
  classical
  calc (((Finset.univ.image (treePathVecs hT ops v w)).erase (0, 0)).image posDirOf).card
      ≤ ((Finset.univ.image (treePathVecs hT ops v w)).erase (0, 0)).card := Finset.card_image_le
    _ ≤ (Finset.univ.image (treePathVecs hT ops v w)).card := Finset.card_erase_le
    _ ≤ 13 * (natCbrt S.n) ^ 2 := uniquePathVecs_card_le hT ops v w

/-- Under `CouplingSizeLe B`, there are at most `(2B + 1)²` distinct positive-ray directions. -/
theorem posDir_image_card_le_const {S : Shape} (hT : S.IsTree) {ops : OpSystem S} {B : ℕ}
    (hB : ops.CouplingSizeLe B) (v w : Fin S.n) :
    (((Finset.univ.image (treePathVecs hT ops v w)).erase (0, 0)).image posDirOf).card ≤
      (2 * B + 1) ^ 2 := by
  classical
  calc (((Finset.univ.image (treePathVecs hT ops v w)).erase (0, 0)).image posDirOf).card
      ≤ ((Finset.univ.image (treePathVecs hT ops v w)).erase (0, 0)).card := Finset.card_image_le
    _ ≤ (Finset.univ.image (treePathVecs hT ops v w)).card := Finset.card_erase_le
    _ ≤ (2 * B + 1) ^ 2 := uniquePathVecs_card_couplingSizeLe hT hB v w

private theorem walkCouplingDelta_axisAligned {S : Shape} {ops : OpSystem S}
    (hA : ops.CouplingAxisAligned) (c : Fin ops.numCouplings) {u v : Fin S.n}
    (p : S.adj.Walk u v) :
    (ops.walkCouplingDelta c p).2 = 0 ∨ (ops.walkCouplingDelta c p).1 = 0 := by
  rcases hA c with hH | hV
  · left
    induction p with
    | nil => rfl
    | @cons a b d _ rest ih =>
      have h2 : (ops.couplingEdgeDelta c a b).2 = 0 := by
        rw [OpSystem.couplingEdgeDelta_eq]
        split_ifs with hc
        · have hy := hH a b hc
          rw [OpSystem.edgeDelta_eq]
          cases ops.op a b with
          | none => rfl
          | some k => cases k <;> dsimp <;> omega
        · rfl
      simp [h2, ih]
  · right
    induction p with
    | nil => rfl
    | @cons a b d _ rest ih =>
      have h1 : (ops.couplingEdgeDelta c a b).1 = 0 := by
        rw [OpSystem.couplingEdgeDelta_eq]
        split_ifs with hc
        · have hx := hV a b hc
          rw [OpSystem.edgeDelta_eq]
          cases ops.op a b with
          | none => rfl
          | some k => cases k <;> dsimp <;> omega
        · rfl
      simp [h1, ih]

private theorem int_mul_sign_eq {x y : ℤ} (hx : x ≠ 0) (h : (x.natAbs : ℤ) * y = x) :
    y = 1 ∨ y = -1 := by
  have habs : (x.natAbs : ℤ) = x ∨ (x.natAbs : ℤ) = -x := by omega
  rcases habs with heq | heq
  · rw [heq] at h
    left
    exact mul_left_cancel₀ hx (by rw [h, mul_one])
  · rw [heq] at h
    right
    exact mul_left_cancel₀ hx (by linarith)

/-- Under `CouplingAxisAligned`, every nonzero path vector has positive-ray direction in
`{(1, 0), (-1, 0), (0, 1), (0, -1)}`, giving at most `4` directions. -/
theorem posDir_image_card_le_axis {S : Shape} (hT : S.IsTree) {ops : OpSystem S}
    (hA : ops.CouplingAxisAligned) (v w : Fin S.n) :
    (((Finset.univ.image (treePathVecs hT ops v w)).erase (0, 0)).image posDirOf).card ≤ 4 := by
  classical
  let card4 : Finset GridPos := {(1, 0), (-1, 0), (0, 1), (0, -1)}
  have hsub : (((Finset.univ.image (treePathVecs hT ops v w)).erase (0, 0)).image posDirOf) ⊆
      card4 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
    rcases Finset.mem_erase.mp hp with ⟨hp0, hpU⟩
    rcases Finset.mem_image.mp hpU with ⟨c, _, rfl⟩
    have hax := walkCouplingDelta_axisAligned hA c (S.treePath hT v w)
    rcases posDirOf_mul_gcd hp0 with ⟨hg, h1, h2⟩
    have hgz : (posMultOf (treePathVecs hT ops v w c) : ℤ) ≠ 0 := by omega
    rcases hax with hy0 | hx0
    · have hd2 : (posDirOf (treePathVecs hT ops v w c)).2 = 0 := by
        have : (posMultOf (treePathVecs hT ops v w c) : ℤ) *
            (posDirOf (treePathVecs hT ops v w c)).2 = 0 := by
          rw [← h2]; exact hy0
        exact (mul_eq_zero.mp this).resolve_left hgz
      have hgcd : posMultOf (treePathVecs hT ops v w c) = (treePathVecs hT ops v w c).1.natAbs := by
        unfold posMultOf; rw [treePathVecs_apply, hy0]; simp
      have hx_ne : (treePathVecs hT ops v w c).1 ≠ 0 := fun h => hp0 (Prod.ext h hy0)
      rw [hgcd] at h1
      rcases int_mul_sign_eq hx_ne h1.symm with h1' | h1'
      · have : posDirOf (treePathVecs hT ops v w c) = (1, 0) := Prod.ext h1' hd2
        rw [this]; simp [card4]
      · have : posDirOf (treePathVecs hT ops v w c) = (-1, 0) := Prod.ext h1' hd2
        rw [this]; simp [card4]
    · have hd1 : (posDirOf (treePathVecs hT ops v w c)).1 = 0 := by
        have : (posMultOf (treePathVecs hT ops v w c) : ℤ) *
            (posDirOf (treePathVecs hT ops v w c)).1 = 0 := by
          rw [← h1]; exact hx0
        exact (mul_eq_zero.mp this).resolve_left hgz
      have hgcd : posMultOf (treePathVecs hT ops v w c) = (treePathVecs hT ops v w c).2.natAbs := by
        unfold posMultOf; rw [treePathVecs_apply, hx0]; simp
      have hy_ne : (treePathVecs hT ops v w c).2 ≠ 0 := fun h => hp0 (Prod.ext hx0 h)
      rw [hgcd] at h2
      rcases int_mul_sign_eq hy_ne h2.symm with h2' | h2'
      · have : posDirOf (treePathVecs hT ops v w c) = (0, 1) := Prod.ext hd1 h2'
        rw [this]; simp [card4]
      · have : posDirOf (treePathVecs hT ops v w c) = (0, -1) := Prod.ext hd1 h2'
        rw [this]; simp [card4]
  calc (((Finset.univ.image (treePathVecs hT ops v w)).erase (0, 0)).image posDirOf).card
      ≤ card4.card := Finset.card_le_card hsub
    _ ≤ 4 := by decide

/-! ### Exact `O(1)` integer segment-box intersection test -/

/-- Exact `O(1)` integer decision procedure for whether the segment `q + [0, S_max] • d`
intersects the open unit box `(-1, 1) × (-1, 1)`. -/
@[expose] def segHitsUnitSquare (q d : GridPos) (S_max : ℕ) : Bool :=
  let a₁ := if d.1 < 0 then -q.1 else q.1
  let d₁ := if d.1 < 0 then -d.1 else d.1
  let a₂ := if d.2 < 0 then -q.2 else q.2
  let d₂ := if d.2 < 0 then -d.2 else d.2
  if d₁ = 0 then
    if d₂ = 0 then decide (a₁ = 0 ∧ a₂ = 0)
    else decide (a₁ = 0 ∧ -1 - a₂ < (S_max : ℤ) * d₂ ∧ 0 < 1 - a₂)
  else if d₂ = 0 then
    decide (a₂ = 0 ∧ -1 - a₁ < (S_max : ℤ) * d₁ ∧ 0 < 1 - a₁)
  else
    decide (0 < 1 - a₁ ∧ 0 < 1 - a₂ ∧
      -1 - a₁ < (S_max : ℤ) * d₁ ∧ -1 - a₂ < (S_max : ℤ) * d₂ ∧
      (-1 - a₁) * d₂ < (1 - a₂) * d₁ ∧ (-1 - a₂) * d₁ < (1 - a₁) * d₂)

/-- An integer has absolute value strictly less than `1` iff it is `0`. -/
theorem abs_lt_one_int_iff (a : ℤ) : |(a : ℝ)| < 1 ↔ a = 0 := by
  rw [abs_lt]
  constructor
  · intro ⟨h1, h2⟩
    have h1' : (-1 : ℤ) < a := by exact_mod_cast h1
    have h2' : a < (1 : ℤ) := by exact_mod_cast h2
    omega
  · rintro rfl; norm_num

private theorem abs_affine_neg_flip (q d : ℤ) (lam : ℝ) :
    |((if d < 0 then -q else q : ℤ) : ℝ) + lam * ((if d < 0 then -d else d : ℤ) : ℝ)| =
      |(q : ℝ) + lam * (d : ℝ)| := by
  by_cases hlt : d < 0
  · simp only [hlt, ↓reduceIte, Int.cast_neg]
    rw [show -(q : ℝ) + lam * -(d : ℝ) = -((q : ℝ) + lam * (d : ℝ)) by ring, abs_neg]
  · simp only [hlt, ↓reduceIte]

/-- Exact specification of `segHitsUnitSquare`. -/
theorem segHitsUnitSquare_iff (q d : GridPos) (S_max : ℕ) :
    segHitsUnitSquare q d S_max = true ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ (S_max : ℝ) ∧
        |(q.1 : ℝ) + lam * (d.1 : ℝ)| < 1 ∧ |(q.2 : ℝ) + lam * (d.2 : ℝ)| < 1 := by
  set a₁ : ℤ := if d.1 < 0 then -q.1 else q.1
  set d₁ : ℤ := if d.1 < 0 then -d.1 else d.1
  set a₂ : ℤ := if d.2 < 0 then -q.2 else q.2
  set d₂ : ℤ := if d.2 < 0 then -d.2 else d.2
  have hd₁_nn : 0 ≤ d₁ := by dsimp [d₁]; split_ifs <;> omega
  have hd₂_nn : 0 ≤ d₂ := by dsimp [d₂]; split_ifs <;> omega
  have hflip1 : ∀ lam : ℝ, |(a₁ : ℝ) + lam * (d₁ : ℝ)| = |(q.1 : ℝ) + lam * (d.1 : ℝ)| :=
    fun lam => abs_affine_neg_flip q.1 d.1 lam
  have hflip2 : ∀ lam : ℝ, |(a₂ : ℝ) + lam * (d₂ : ℝ)| = |(q.2 : ℝ) + lam * (d.2 : ℝ)| :=
    fun lam => abs_affine_neg_flip q.2 d.2 lam
  have htarget :
      (∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ (S_max : ℝ) ∧
        |(q.1 : ℝ) + lam * (d.1 : ℝ)| < 1 ∧ |(q.2 : ℝ) + lam * (d.2 : ℝ)| < 1) ↔
      (∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ (S_max : ℝ) ∧
        |(a₁ : ℝ) + lam * (d₁ : ℝ)| < 1 ∧ |(a₂ : ℝ) + lam * (d₂ : ℝ)| < 1) := by
    constructor
    · rintro ⟨lam, h0, hS, h1, h2⟩
      exact ⟨lam, h0, hS, by rw [hflip1]; exact h1, by rw [hflip2]; exact h2⟩
    · rintro ⟨lam, h0, hS, h1, h2⟩
      exact ⟨lam, h0, hS, by rw [← hflip1]; exact h1, by rw [← hflip2]; exact h2⟩
  rw [htarget]
  unfold segHitsUnitSquare
  change (if d₁ = 0 then
    if d₂ = 0 then decide (a₁ = 0 ∧ a₂ = 0)
    else decide (a₁ = 0 ∧ -1 - a₂ < (S_max : ℤ) * d₂ ∧ 0 < 1 - a₂)
  else if d₂ = 0 then
    decide (a₂ = 0 ∧ -1 - a₁ < (S_max : ℤ) * d₁ ∧ 0 < 1 - a₁)
  else
    decide (0 < 1 - a₁ ∧ 0 < 1 - a₂ ∧
      -1 - a₁ < (S_max : ℤ) * d₁ ∧ -1 - a₂ < (S_max : ℤ) * d₂ ∧
      (-1 - a₁) * d₂ < (1 - a₂) * d₁ ∧ (-1 - a₂) * d₁ < (1 - a₁) * d₂)) = true ↔ _
  by_cases hz1 : d₁ = 0
  · simp only [hz1, ↓reduceIte]
    by_cases hz2 : d₂ = 0
    · simp only [hz2, ↓reduceIte, decide_eq_true_eq, Int.cast_zero, mul_zero, add_zero,
        abs_lt_one_int_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨0, le_refl 0, Nat.cast_nonneg _, h1, h2⟩
      · rintro ⟨_, _, _, h1, h2⟩; exact ⟨h1, h2⟩
    · have hd2_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < d₂)
      simp only [hz2, ↓reduceIte, decide_eq_true_eq, Int.cast_zero, mul_zero, add_zero,
        abs_lt_one_int_iff]
      constructor
      · rintro ⟨ha1, hlo, hhi⟩
        have hloR : (-1 : ℝ) - (a₂ : ℝ) < (S_max : ℝ) * (d₂ : ℝ) := by exact_mod_cast hlo
        have hhiR : (0 : ℝ) < 1 - (a₂ : ℝ) := by exact_mod_cast hhi
        by_cases hS0 : S_max = 0
        · subst hS0
          simp only [Nat.cast_zero, zero_mul] at hloR
          refine ⟨0, le_refl 0, by simp, ha1,
            abs_lt.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
        · have hSpos : (0 : ℝ) < (S_max : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
          let L : ℝ := max 0 (((-1 : ℝ) - (a₂ : ℝ)) / (d₂ : ℝ))
          let U : ℝ := min (S_max : ℝ) ((1 - (a₂ : ℝ)) / (d₂ : ℝ))
          have hLU : L < U := by
            apply max_lt
            · exact lt_min hSpos (div_pos hhiR hd2_pos)
            · exact lt_min ((div_lt_iff₀ hd2_pos).mpr hloR)
                (div_lt_div_of_pos_right (by linarith) hd2_pos)
          let lam : ℝ := (L + U) / 2
          have hL_lt : L < lam := by dsimp [lam]; linarith
          have hlam_lt : lam < U := by dsimp [lam]; linarith
          refine ⟨lam, le_trans (le_max_left _ _) (le_of_lt hL_lt),
            le_trans (le_of_lt hlam_lt) (min_le_left _ _), ha1, abs_lt.mpr ⟨?_, ?_⟩⟩
          · have h1 : ((-1 : ℝ) - (a₂ : ℝ)) / (d₂ : ℝ) < lam :=
              lt_of_le_of_lt (le_max_right _ _) hL_lt
            have h2 := (div_lt_iff₀ hd2_pos).mp h1
            linarith
          · have h1 : lam < (1 - (a₂ : ℝ)) / (d₂ : ℝ) :=
              lt_of_lt_of_le hlam_lt (min_le_right _ _)
            have h2 := (lt_div_iff₀ hd2_pos).mp h1
            linarith
      · rintro ⟨lam, h0, hS, ha1, h2⟩
        rw [abs_lt] at h2
        refine ⟨ha1, ?_, ?_⟩
        · have hR : ((-1 - a₂ : ℤ) : ℝ) < (((S_max : ℤ) * d₂ : ℤ) : ℝ) := by
            push_cast; nlinarith
          exact_mod_cast hR
        · have hR : ((0 : ℤ) : ℝ) < ((1 - a₂ : ℤ) : ℝ) := by push_cast; nlinarith
          exact_mod_cast hR
  · simp only [hz1, ↓reduceIte]
    have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < d₁)
    by_cases hz2 : d₂ = 0
    · simp only [hz2, ↓reduceIte, decide_eq_true_eq, Int.cast_zero, mul_zero, add_zero,
        abs_lt_one_int_iff]
      constructor
      · rintro ⟨ha2, hlo, hhi⟩
        have hloR : (-1 : ℝ) - (a₁ : ℝ) < (S_max : ℝ) * (d₁ : ℝ) := by exact_mod_cast hlo
        have hhiR : (0 : ℝ) < 1 - (a₁ : ℝ) := by exact_mod_cast hhi
        by_cases hS0 : S_max = 0
        · subst hS0
          simp only [Nat.cast_zero, zero_mul] at hloR
          refine ⟨0, le_refl 0, by simp,
            abs_lt.mpr ⟨by simp; linarith, by simp; linarith⟩, ha2⟩
        · have hSpos : (0 : ℝ) < (S_max : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
          let L : ℝ := max 0 (((-1 : ℝ) - (a₁ : ℝ)) / (d₁ : ℝ))
          let U : ℝ := min (S_max : ℝ) ((1 - (a₁ : ℝ)) / (d₁ : ℝ))
          have hLU : L < U := by
            apply max_lt
            · exact lt_min hSpos (div_pos hhiR hd1_pos)
            · exact lt_min ((div_lt_iff₀ hd1_pos).mpr hloR)
                (div_lt_div_of_pos_right (by linarith) hd1_pos)
          let lam : ℝ := (L + U) / 2
          have hL_lt : L < lam := by dsimp [lam]; linarith
          have hlam_lt : lam < U := by dsimp [lam]; linarith
          refine ⟨lam, le_trans (le_max_left _ _) (le_of_lt hL_lt),
            le_trans (le_of_lt hlam_lt) (min_le_left _ _), abs_lt.mpr ⟨?_, ?_⟩, ha2⟩
          · have h1 := (div_lt_iff₀ hd1_pos).mp (lt_of_le_of_lt (le_max_right _ _) hL_lt)
            linarith
          · have h1 := (lt_div_iff₀ hd1_pos).mp (lt_of_lt_of_le hlam_lt (min_le_right _ _))
            linarith
      · rintro ⟨lam, h0, hS, h1, ha2⟩
        rw [abs_lt] at h1
        refine ⟨ha2, ?_, ?_⟩
        · have hR : ((-1 - a₁ : ℤ) : ℝ) < (((S_max : ℤ) * d₁ : ℤ) : ℝ) := by
            push_cast; nlinarith
          exact_mod_cast hR
        · have hR : ((0 : ℤ) : ℝ) < ((1 - a₁ : ℤ) : ℝ) := by push_cast; nlinarith
          exact_mod_cast hR
    · have hd2_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < d₂)
      simp only [hz2, ↓reduceIte, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        have h1R : (0 : ℝ) < 1 - (a₁ : ℝ) := by exact_mod_cast h1
        have h2R : (0 : ℝ) < 1 - (a₂ : ℝ) := by exact_mod_cast h2
        have h3R : (-1 : ℝ) - (a₁ : ℝ) < (S_max : ℝ) * (d₁ : ℝ) := by exact_mod_cast h3
        have h4R : (-1 : ℝ) - (a₂ : ℝ) < (S_max : ℝ) * (d₂ : ℝ) := by exact_mod_cast h4
        have h5R : ((-1 : ℝ) - (a₁ : ℝ)) * (d₂ : ℝ) < (1 - (a₂ : ℝ)) * (d₁ : ℝ) := by
          exact_mod_cast h5
        have h6R : ((-1 : ℝ) - (a₂ : ℝ)) * (d₁ : ℝ) < (1 - (a₁ : ℝ)) * (d₂ : ℝ) := by
          exact_mod_cast h6
        by_cases hS0 : S_max = 0
        · subst hS0
          simp only [Nat.cast_zero, zero_mul] at h3R h4R
          refine ⟨0, le_refl 0, by simp,
            abs_lt.mpr ⟨by simp; linarith, by simp; linarith⟩,
            abs_lt.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
        · have hSpos : (0 : ℝ) < (S_max : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
          let L : ℝ := max 0 (max (((-1 : ℝ) - (a₁ : ℝ)) / (d₁ : ℝ))
            (((-1 : ℝ) - (a₂ : ℝ)) / (d₂ : ℝ)))
          let U : ℝ := min (S_max : ℝ) (min ((1 - (a₁ : ℝ)) / (d₁ : ℝ))
            ((1 - (a₂ : ℝ)) / (d₂ : ℝ)))
          have hLU : L < U := by
            apply max_lt
            · exact lt_min hSpos (lt_min (div_pos h1R hd1_pos) (div_pos h2R hd2_pos))
            · apply max_lt
              · exact lt_min ((div_lt_iff₀ hd1_pos).mpr h3R)
                  (lt_min (div_lt_div_of_pos_right (by linarith) hd1_pos)
                    ((div_lt_div_iff₀ hd1_pos hd2_pos).mpr h5R))
              · exact lt_min ((div_lt_iff₀ hd2_pos).mpr h4R)
                  (lt_min ((div_lt_div_iff₀ hd2_pos hd1_pos).mpr h6R)
                    (div_lt_div_of_pos_right (by linarith) hd2_pos))
          let lam : ℝ := (L + U) / 2
          have hL_lt : L < lam := by dsimp [lam]; linarith
          have hlam_lt : lam < U := by dsimp [lam]; linarith
          refine ⟨lam, le_trans (le_max_left _ _) (le_of_lt hL_lt),
            le_trans (le_of_lt hlam_lt) (min_le_left _ _),
            abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
          · have hlt := (div_lt_iff₀ hd1_pos).mp
              (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hL_lt)
            linarith
          · have hlt := (lt_div_iff₀ hd1_pos).mp
              (lt_of_lt_of_le hlam_lt (le_trans (min_le_right _ _) (min_le_left _ _)))
            linarith
          · have hlt := (div_lt_iff₀ hd2_pos).mp
              (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hL_lt)
            linarith
          · have hlt := (lt_div_iff₀ hd2_pos).mp
              (lt_of_lt_of_le hlam_lt (le_trans (min_le_right _ _) (min_le_right _ _)))
            linarith
      · rintro ⟨lam, h0, hS, h1, h2⟩
        rw [abs_lt] at h1 h2
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact_mod_cast (by push_cast; nlinarith : ((0 : ℤ) : ℝ) < ((1 - a₁ : ℤ) : ℝ))
        · exact_mod_cast (by push_cast; nlinarith : ((0 : ℤ) : ℝ) < ((1 - a₂ : ℤ) : ℝ))
        · exact_mod_cast (by push_cast; nlinarith :
            ((-1 - a₁ : ℤ) : ℝ) < (((S_max : ℤ) * d₁ : ℤ) : ℝ))
        · exact_mod_cast (by push_cast; nlinarith :
            ((-1 - a₂ : ℤ) : ℝ) < (((S_max : ℤ) * d₂ : ℤ) : ℝ))
        · exact_mod_cast (by push_cast; nlinarith :
            (((-1 - a₁) * d₂ : ℤ) : ℝ) < (((1 - a₂) * d₁ : ℤ) : ℝ))
        · exact_mod_cast (by push_cast; nlinarith :
            (((-1 - a₂) * d₁ : ℤ) : ℝ) < (((1 - a₁) * d₂ : ℤ) : ℝ))

end

end Papers.arxiv_2305_01015
