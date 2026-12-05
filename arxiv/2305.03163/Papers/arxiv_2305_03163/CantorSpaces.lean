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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order

/-!
# Dyadic and Ternary Cantor Spaces

Formalization of Examples `\ref{ex:Cantor2}` and `\ref{ex:Cantor3}` from Section 4 of
Christian Bargetz, Adam Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free
spaces* (`arXiv:2305.03163`, `main.tex`, lines 912–939) under
standard Lean axioms.

## Main declarations

- `dyadicCantorNorm`, `DyadicCantorSub`, `dyadicCantorNorm_injective`,
  `range_dyadicCantorNorm`, `DyadicCantorSub.isIsoscelesFree`,
  `DyadicCantorSub.isUltrahomogeneous`, `CantorPowTwo`, `CantorPowTwo.norm_eq`,
  `CantorPowTwo.dist_eq`, `CantorPowTwo.compactSpace`, `CantorPowTwo.completeSpace`,
  `dyadicCantorIncl`, `denseRange_dyadicCantorIncl`, `completionDyadicCantorEquiv`,
  `isZ2Normable_cantorPowTwo`, `isUniquelyHomogeneousOfDegree_one_cantorPowTwo`,
  `isBooleanMetricSpace_cantorPowTwo`, `not_isIsoscelesFree_cantorPowTwo`,
  `not_isHomogeneousOfDegree_two_cantorPowTwo`: dyadic Cantor space `2^ℕ` as completion of
  `2^{(ℕ)}`, a Boolean metric space that is neither isosceles-free nor $2$-homogeneous.
- `ternaryCantorNorm`, `TernaryCantorSub`, `CantorPowThree`, `CantorPowThree.norm_eq`,
  `CantorPowThree.dist_eq`, `CantorPowThree.compactSpace`, `CantorPowThree.completeSpace`,
  `ternaryCantorIncl`, `denseRange_ternaryCantorIncl`, `completionTernaryCantorEquiv`,
  `CantorPowThree.injective_norm`, `ternaryCantorNorm_injective`,
  `TernaryCantorSub.isIsoscelesFree`, `TernaryCantorSub.isUltrahomogeneous`,
  `CantorPowThree.isIsoscelesFree`, `CantorPowThree.isHomogeneousOfDegree_one`,
  `CantorPowThree.isUltrahomogeneous`, `isBooleanMetricSpace_cantorPowThree`: ternary Cantor
  space `2^ℕ` as completion of `2^{(ℕ)}`, a compact homogeneous isosceles-free space.

## Source correspondence

- `\label{ex:Cantor2}` (`main.tex` lines 912–926): `DyadicCantorSub`, `CantorPowTwo`,
  `isBooleanMetricSpace_cantorPowTwo`, `not_isIsoscelesFree_cantorPowTwo`,
  `not_isHomogeneousOfDegree_two_cantorPowTwo`.
- `\label{ex:Cantor3}` (`main.tex` lines 928–934): `TernaryCantorSub`, `CantorPowThree`,
  `CantorPowThree.isIsoscelesFree`, `CantorPowThree.isUltrahomogeneous`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Example: Dyadic Cantor space and its completion -/

section Cantor2

/-- The additive norm on `FinsetVec ℕ` with weights `r n = 2⁻¹ ^ n`. -/
noncomputable def dyadicCantorNorm : AddGroupNorm (FinsetVec ℕ) :=
  additiveNorm (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) fun _ ↦ by positivity

@[simp, grind =] theorem dyadicCantorNorm_apply (u : FinsetVec ℕ) :
    dyadicCantorNorm u = ∑ n ∈ u.supp, (2 : ℝ)⁻¹ ^ n := rfl

/-- The dense homogeneous isosceles-free subspace `2^{(ℕ)}` of the dyadic Cantor space. -/
abbrev DyadicCantorSub : Type := Z2NormedSpace ℕ dyadicCantorNorm

private lemma sum_inv_two_pow_injective :
    Function.Injective (fun s : Finset ℕ ↦ ∑ n ∈ s, (2 : ℝ)⁻¹ ^ n) := by
  intro s t hst; classical
  let N : ℕ := (s ∪ t).sup id
  have hN : ∀ u : Finset ℕ, u ⊆ s ∪ t → ∀ n ∈ u, n ≤ N := fun _ hu n hn ↦
    Finset.le_sup (f := id) (hu hn)
  have hmul : (2 : ℝ) ^ N * ∑ n ∈ s, (2 : ℝ)⁻¹ ^ n =
      (2 : ℝ) ^ N * ∑ n ∈ t, (2 : ℝ)⁻¹ ^ n := congrArg ((2 : ℝ) ^ N * ·) hst
  have hconv : ∀ (u : Finset ℕ), (∀ n ∈ u, n ≤ N) →
      (2 : ℝ) ^ N * ∑ n ∈ u, (2 : ℝ)⁻¹ ^ n =
        ((∑ k ∈ u.image (fun n ↦ N - n), 2 ^ k : ℕ) : ℝ) := fun u huN ↦ by
    rw [Finset.mul_sum, Nat.cast_sum, Finset.sum_image]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      calc (2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ n
          = (2 : ℝ) ^ (N - n + n) * (2 : ℝ)⁻¹ ^ n := by rw [Nat.sub_add_cancel (huN n hn)]
        _ = (2 : ℝ) ^ (N - n) * ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n) := by rw [pow_add, mul_assoc]
        _ = ((2 ^ (N - n) : ℕ) : ℝ) := by
            rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]; push_cast; rfl
    · intro a ha b hb hab; dsimp only at hab; have := huN a ha; have := huN b hb; omega
  rw [hconv s (hN s Finset.subset_union_left),
    hconv t (hN t Finset.subset_union_right)] at hmul
  have himg := sum_two_pow_injective (Nat.cast_injective hmul)
  refine Finset.ext fun n ↦ ?_
  have hin : N - n ∈ s.image (fun k ↦ N - k) ↔ N - n ∈ t.image (fun k ↦ N - k) := by rw [himg]
  exact ⟨fun hns ↦ let ⟨m, hmt, hm⟩ := Finset.mem_image.mp (hin.mp (Finset.mem_image_of_mem _ hns));
      (by have := hN s Finset.subset_union_left n hns
          have := hN t Finset.subset_union_right m hmt; omega : m = n) ▸ hmt,
    fun hnt ↦ let ⟨m, hms, hm⟩ := Finset.mem_image.mp (hin.mpr (Finset.mem_image_of_mem _ hnt));
      (by have := hN s Finset.subset_union_left m hms
          have := hN t Finset.subset_union_right n hnt; omega : m = n) ▸ hms⟩

/-- `dyadicCantorNorm` is injective. -/
theorem dyadicCantorNorm_injective : Function.Injective dyadicCantorNorm := fun _ _ huv ↦
  FinsetVec.ext (sum_inv_two_pow_injective huv)

private lemma sum_inv_two_pow_range_lt (N : ℕ) :
    ∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n = 2 - 2 * (2 : ℝ)⁻¹ ^ N := by
  induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- The range of `dyadicCantorNorm` is the set of dyadic rationals in `[0, 2)`. -/
theorem range_dyadicCantorNorm :
    Set.range dyadicCantorNorm =
      {r : ℝ | 0 ≤ r ∧ r < 2 ∧ ∃ m k : ℕ, r = (m : ℝ) / 2 ^ k} := by
  have hpow : ∀ {k n : ℕ}, n ≤ k → (2 : ℝ)⁻¹ ^ n = ((2 ^ (k - n) : ℕ) : ℝ) / 2 ^ k := by
    intro k n hnk
    rw [inv_pow, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
    norm_cast; rw [← pow_add, Nat.sub_add_cancel hnk]
  ext r; simp only [Set.mem_range, dyadicCantorNorm_apply, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    refine ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_, ?_⟩
    · classical
      let N : ℕ := u.supp.sup id + 1
      have hle : ∑ n ∈ u.supp, (2 : ℝ)⁻¹ ^ n ≤ ∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)))
          fun _ _ _ ↦ by positivity
      rw [sum_inv_two_pow_range_lt N] at hle
      linarith [show (0 : ℝ) < 2 * (2 : ℝ)⁻¹ ^ N by positivity]
    · classical
      let k : ℕ := u.supp.sup id
      refine ⟨∑ n ∈ u.supp, 2 ^ (k - n), k, ?_⟩
      rw [Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun n hn ↦ hpow (Finset.le_sup (f := id) hn)
  · rintro ⟨_, hr2, m, k, rfl⟩
    have hm_lt : m < 2 ^ (k + 1) := by
      have h1 : (m : ℝ) < 2 * (2 : ℝ) ^ k := (div_lt_iff₀ (by positivity)).mp hr2
      exact_mod_cast (by simpa [pow_succ'] using h1 : (m : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ))
    obtain ⟨t, ht⟩ := sum_two_pow_surjective m
    have ht_le : ∀ j ∈ t, j ≤ k := fun j hj ↦ by
      have hpow' : 2 ^ j ≤ m := ht ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
      by_contra hjk
      have hle : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (Nat.lt_of_not_ge hjk)
      omega
    refine ⟨⟨t.image (fun j ↦ k - j)⟩, ?_⟩
    change ∑ n ∈ t.image (fun j ↦ k - j), (2 : ℝ)⁻¹ ^ n = (m : ℝ) / 2 ^ k
    rw [Finset.sum_image (fun a ha b hb _ ↦ by have := ht_le a ha; have := ht_le b hb; omega),
      ← ht, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simpa [Nat.sub_sub_self (ht_le j hj)] using hpow (Nat.sub_le k j)

/-- `DyadicCantorSub` is isosceles-free. -/
instance DyadicCantorSub.isIsoscelesFree : IsIsoscelesFree DyadicCantorSub :=
  Z2NormedSpace.isIsoscelesFree_of_injective dyadicCantorNorm_injective

/-- `DyadicCantorSub` is ultrahomogeneous. -/
theorem DyadicCantorSub.isUltrahomogeneous : IsUltrahomogeneous DyadicCantorSub :=
  Z2NormedSpace.isUltrahomogeneous_of_injective dyadicCantorNorm_injective

/-- The Cantor space `2^ℕ` equipped with the dyadic metric `∑' n, |x n - y n| * 2⁻¹ ^ n`. -/
@[ext] structure CantorPowTwo where
  /-- Underlying `ZMod 2`-valued sequence. -/
  val : ℕ → ZMod 2

/-- Additive commutative group structure on `CantorPowTwo`. -/
instance : AddCommGroup CantorPowTwo :=
  (Equiv.mk CantorPowTwo.val CantorPowTwo.mk (fun _ ↦ rfl) (fun _ ↦ rfl)).addCommGroup

/-- `ZMod 2`-vector space structure on `CantorPowTwo`. -/
instance : Module (ZMod 2) CantorPowTwo where
  smul c x := ⟨fun n ↦ c * x.val n⟩
  one_smul _ := CantorPowTwo.ext (funext fun _ ↦ one_mul _)
  mul_smul _ _ _ := CantorPowTwo.ext (funext fun _ ↦ mul_assoc _ _ _)
  smul_zero _ := CantorPowTwo.ext (funext fun _ ↦ mul_zero _)
  smul_add _ _ _ := CantorPowTwo.ext (funext fun _ ↦ mul_add _ _ _)
  add_smul _ _ _ := CantorPowTwo.ext (funext fun _ ↦ add_mul _ _ _)
  zero_smul _ := CantorPowTwo.ext (funext fun _ ↦ zero_mul _)

@[simp, grind =] theorem CantorPowTwo.val_zero (n : ℕ) : (0 : CantorPowTwo).val n = 0 := rfl
@[simp, grind =] theorem CantorPowTwo.val_add (x y : CantorPowTwo) (n : ℕ) :
    (x + y).val n = x.val n + y.val n := rfl
@[simp, grind =] theorem CantorPowTwo.val_neg (x : CantorPowTwo) (n : ℕ) :
    (-x).val n = -x.val n := rfl
@[simp, grind =] theorem CantorPowTwo.val_sub (x y : CantorPowTwo) (n : ℕ) :
    (x - y).val n = x.val n - y.val n := rfl
@[simp, grind =] theorem CantorPowTwo.val_smul (c : ZMod 2) (x : CantorPowTwo) (n : ℕ) :
    (c • x).val n = c * x.val n := rfl

/-- Normed additive commutative group structure on `CantorPowTwo`. -/
noncomputable instance : NormedAddCommGroup CantorPowTwo :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ∑' n : ℕ, if x.val n = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ ^ n
      map_zero' := by simp
      add_le' := fun x y ↦ cantor_add_le (by positivity) (by norm_num) x.val y.val
      neg' := fun x ↦ by simp
      eq_zero_of_map_eq_zero' := fun x hx ↦ CantorPowTwo.ext (funext fun n ↦
        cantor_eq_zero_of_tsum_eq_zero (by norm_num) (by norm_num) hx n) }

/-- Explicit series formula for the norm on `CantorPowTwo`. -/
theorem CantorPowTwo.norm_eq (x : CantorPowTwo) :
    ‖x‖ = ∑' n : ℕ, if x.val n = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ ^ n := rfl

/-- Explicit series formula for the distance on `CantorPowTwo`. -/
theorem CantorPowTwo.dist_eq (x y : CantorPowTwo) :
    dist x y = ∑' n : ℕ, if x.val n = y.val n then (0 : ℝ) else (2 : ℝ)⁻¹ ^ n := by
  rw [dist_eq_norm, CantorPowTwo.norm_eq]
  exact tsum_congr fun n ↦ by simp [CantorPowTwo.val_sub, sub_eq_zero]

/-- `CantorPowTwo` is compact. -/
instance CantorPowTwo.compactSpace : CompactSpace CantorPowTwo := by
  refine compactSpace_of_cantor_surj (r := (2 : ℝ)⁻¹) (by norm_num)
    (fun b ↦ ⟨fun n ↦ if b n then 1 else 0⟩)
    (fun x ↦ ⟨fun n ↦ x.val n ≠ 0, CantorPowTwo.ext (funext fun n ↦ by
      rcases zmod2_eq_zero_or_one (x.val n) with h | h <;> simp [h])⟩)
    fun b₁ b₂ N hb ↦ by
      rw [dist_eq_norm, CantorPowTwo.norm_eq]
      exact cantor_tail_bound (by positivity) (by norm_num) fun n hn ↦ by
        simp [CantorPowTwo.val_sub, hb n hn]

/-- `CantorPowTwo` is complete. -/
instance CantorPowTwo.completeSpace : CompleteSpace CantorPowTwo :=
  completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete

/-- Canonical isometric embedding of `DyadicCantorSub` into `CantorPowTwo`. -/
noncomputable def dyadicCantorIncl : IsometryEmbedding DyadicCantorSub CantorPowTwo where
  toFun u := ⟨fun n ↦ if n ∈ u.toFinsetVec.supp then 1 else 0⟩
  isometry_toFun :=
    cantor_incl_isometry CantorPowTwo.val (2 : ℝ)⁻¹ (fun _ ↦ by positivity)
      CantorPowTwo.norm_eq CantorPowTwo.val_sub _ fun _ _ ↦ rfl

@[simp, grind =] theorem dyadicCantorIncl_apply (u : DyadicCantorSub) (n : ℕ) :
    (dyadicCantorIncl u).val n = if n ∈ u.toFinsetVec.supp then 1 else 0 := rfl

/-- The embedding `dyadicCantorIncl` has dense range in `CantorPowTwo`. -/
theorem denseRange_dyadicCantorIncl : DenseRange dyadicCantorIncl :=
  cantor_incl_denseRange CantorPowTwo.val (2 : ℝ)⁻¹ (by norm_num) (by norm_num)
    CantorPowTwo.norm_eq CantorPowTwo.val_sub dyadicCantorIncl fun _ _ ↦ rfl

/-- Isometric equivalence `UniformSpace.Completion DyadicCantorSub ≃ᵢ CantorPowTwo`. -/
noncomputable def completionDyadicCantorEquiv :
    UniformSpace.Completion DyadicCantorSub ≃ᵢ CantorPowTwo :=
  ⟨Equiv.ofBijective (UniformSpace.Completion.extension dyadicCantorIncl)
      (by exact ⟨dyadicCantorIncl.isometry.completion_extension.injective,
        surjective_completion_extension dyadicCantorIncl denseRange_dyadicCantorIncl⟩),
    by exact dyadicCantorIncl.isometry.completion_extension⟩

@[simp, grind =] theorem completionDyadicCantorEquiv_coe (u : DyadicCantorSub) :
    completionDyadicCantorEquiv (u : UniformSpace.Completion DyadicCantorSub) =
      dyadicCantorIncl u :=
  UniformSpace.Completion.extension_coe dyadicCantorIncl.isometry.uniformContinuous u

/-- `CantorPowTwo` is $\mathbb{Z}_2$-normable. -/
theorem isZ2Normable_cantorPowTwo : IsZ2Normable CantorPowTwo :=
  (isZ2Normable_iff_exists_normedAddCommGroup CantorPowTwo).mpr
    ⟨CantorPowTwo, inferInstance, inferInstance, ⟨IsometryEquiv.refl CantorPowTwo⟩⟩

private lemma two_inv_tail_eq (m : ℕ) :
    (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + (m + 1))) = (2 : ℝ)⁻¹ ^ m := by
  rw [cantor_pow_tail_sum (by positivity) (by norm_num) m, pow_succ']; ring

/-- In `CantorPowTwo`, every sequence that is not eventually constant is the unique element of
its norm. -/
theorem CantorPowTwo.eq_of_norm_eq_of_not_eventuallyConst {x y : CantorPowTwo}
    (hx : ¬ ∃ N : ℕ, ∀ n ≥ N, x.val n = x.val N) (hnorm : ‖y‖ = ‖x‖) : y = x := by
  by_contra hne
  obtain ⟨n₀, hlt, hn₀_ne⟩ := exists_first_diff fun h ↦ hne (CantorPowTwo.ext h).symm
  have hsx := cantor_summable (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num) x.val
  have hsy := cantor_summable (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num) y.val
  have hsx_tail := (summable_nat_add_iff (n₀ + 1)).mpr hsx
  have hsy_tail := (summable_nat_add_iff (n₀ + 1)).mpr hsy
  rw [CantorPowTwo.norm_eq, CantorPowTwo.norm_eq,
    cantor_series_split_at (by positivity) (by norm_num) x.val n₀,
    cantor_series_split_at (by positivity) (by norm_num) y.val n₀] at hnorm
  have hhead : ∑ n ∈ Finset.range n₀, (if y.val n = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ ^ n) =
      ∑ n ∈ Finset.range n₀, (if x.val n = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ ^ n) :=
    Finset.sum_congr rfl fun n hn ↦ by simp [hlt n (Finset.mem_range.mp hn)]
  rw [hhead] at hnorm
  have hgeom : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + (n₀ + 1))) := by
    simpa [pow_add] using (summable_geometric_of_lt_one (by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_right ((2 : ℝ)⁻¹ ^ (n₀ + 1))
  have hpow2 : (2 : ℝ)⁻¹ ^ (n₀ + 1) / (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ ^ n₀ := by rw [pow_succ']; ring
  have h_nn : ∀ f : ℕ → ZMod 2, ∀ k, 0 ≤ if f (k + (n₀ + 1)) = 0 then (0 : ℝ)
      else (2 : ℝ)⁻¹ ^ (k + (n₀ + 1)) := fun f k ↦ ite_nonneg le_rfl (by positivity)
  rcases zmod2_eq_zero_or_one (x.val n₀) with hx0 | hx1
  · have hy1 := (zmod2_eq_zero_or_one (y.val n₀)).resolve_left fun hy0 ↦ hn₀_ne (hx0.trans hy0.symm)
    have hx_le := (hsx_tail.tsum_le_tsum (fun k ↦ by split_ifs <;> [positivity; exact le_rfl])
      hgeom).trans_eq ((cantor_pow_tail_sum (by positivity) (by norm_num) n₀).trans hpow2)
    have hy_nn : 0 ≤ ∑' k : ℕ, if y.val (k + (n₀ + 1)) = 0 then (0 : ℝ)
        else (2 : ℝ)⁻¹ ^ (k + (n₀ + 1)) := tsum_nonneg (h_nn y.val)
    simp only [hx0, ↓reduceIte, hy1, show (1 : ZMod 2) ≠ 0 by decide] at hnorm
    have hxtail_full : (∑' k : ℕ, if x.val (k + (n₀ + 1)) = 0 then (0 : ℝ)
        else (2 : ℝ)⁻¹ ^ (k + (n₀ + 1))) = (2 : ℝ)⁻¹ ^ n₀ := by linarith
    apply hx; refine ⟨n₀ + 1, fun n hn ↦ ?_⟩
    have hn_eq : ∀ k : ℕ, x.val (k + (n₀ + 1)) = 1 := fun k ↦ by
      by_contra hxk
      have hxk0 := (zmod2_eq_zero_or_one _).resolve_right hxk
      have hlt_sum := hsx_tail.tsum_lt_tsum (i := k)
        (fun j ↦ by split_ifs <;> [positivity; exact le_rfl]) (by simp [hxk0]) hgeom
      rw [hxtail_full, cantor_pow_tail_sum (by positivity) (by norm_num) n₀, hpow2] at hlt_sum
      exact lt_irrefl _ hlt_sum
    exact ((congrArg x.val (Nat.sub_add_cancel hn).symm).trans (hn_eq _)).trans
      (by simpa using hn_eq 0 : x.val (n₀ + 1) = 1).symm
  · have hy0 := (zmod2_eq_zero_or_one (y.val n₀)).resolve_right fun hy1 ↦
      hn₀_ne (hx1.trans hy1.symm)
    have hy_le := (hsy_tail.tsum_le_tsum (fun k ↦ by split_ifs <;> [positivity; exact le_rfl])
      hgeom).trans_eq ((cantor_pow_tail_sum (by positivity) (by norm_num) n₀).trans hpow2)
    have hx_nn : 0 ≤ ∑' k : ℕ, if x.val (k + (n₀ + 1)) = 0 then (0 : ℝ)
        else (2 : ℝ)⁻¹ ^ (k + (n₀ + 1)) := tsum_nonneg (h_nn x.val)
    simp only [hx1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, hy0] at hnorm
    have hxtail_zero : (∑' k : ℕ, if x.val (k + (n₀ + 1)) = 0 then (0 : ℝ)
        else (2 : ℝ)⁻¹ ^ (k + (n₀ + 1))) = 0 := by linarith
    apply hx; refine ⟨n₀ + 1, fun n hn ↦ ?_⟩
    have hn_eq : ∀ k : ℕ, x.val (k + (n₀ + 1)) = 0 := fun k ↦ by
      have hle := hsx_tail.le_tsum k fun j _ ↦ h_nn x.val j
      rw [hxtail_zero] at hle; split_ifs at hle with h0 <;>
        [exact h0; exact absurd hle (not_le_of_gt (by positivity))]
    exact ((congrArg x.val (Nat.sub_add_cancel hn).symm).trans (hn_eq _)).trans
      (by simpa using hn_eq 0 : x.val (n₀ + 1) = 0).symm

/-- Non-eventually-constant sequences form a dense subset of `CantorPowTwo`. -/
theorem CantorPowTwo.dense_not_eventuallyConst :
    Dense {x : CantorPowTwo | ¬ ∃ N : ℕ, ∀ n ≥ N, x.val n = x.val N} := by
  rw [Metric.dense_iff]; intro z ε hε
  obtain ⟨N, hN⟩ := exists_pow_div_lt (r := (2 : ℝ)⁻¹) (by norm_num) hε
  let x : CantorPowTwo := ⟨fun n ↦ if n < N then z.val n else if Even n then 1 else 0⟩
  refine ⟨x, ?_, fun ⟨M, hM⟩ ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, CantorPowTwo.norm_eq]
    exact lt_of_le_of_lt (cantor_tail_bound (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
      (f := (x - z).val) (N := N) fun n hn ↦ by simp [x, CantorPowTwo.val_sub, hn]) hN
  · let k := max M N
    have h1 : ¬ 2 * k < N := by omega
    have h2 : ¬ 2 * k + 1 < N := by omega
    have hne : x.val (2 * k) ≠ x.val (2 * k + 1) := by
      simp [x, h1, h2, Nat.not_even_two_mul_add_one k]
    exact hne ((hM (2 * k) (by omega)).trans (hM (2 * k + 1) (by omega)).symm)

/-- `CantorPowTwo` is uniquely $1$-homogeneous. -/
theorem isUniquelyHomogeneousOfDegree_one_cantorPowTwo :
    IsUniquelyHomogeneousOfDegree CantorPowTwo 1 := by
  have h1 : IsHomogeneousOfDegree CantorPowTwo 1 :=
    isZ2Normable_cantorPowTwo.isHomogeneousOfDegree_one
  have hfix0 : ∀ φ : CantorPowTwo ≃ᵢ CantorPowTwo, φ 0 = 0 → φ = IsometryEquiv.refl _ := by
    intro φ hφ0
    refine IsometryEquiv.ext (congrFun (φ.continuous.ext_on
      CantorPowTwo.dense_not_eventuallyConst continuous_id fun x hx ↦
        CantorPowTwo.eq_of_norm_eq_of_not_eventuallyConst hx ?_))
    calc ‖φ x‖ = dist (φ x) 0 := (dist_zero_right _).symm
      _ = dist (φ x) (φ 0) := by rw [hφ0]
      _ = dist x 0 := φ.dist_eq x 0
      _ = ‖x‖ := dist_zero_right x
  rw [isUniquelyHomogeneousOfDegree_one_iff]; intro x y
  obtain ⟨F, hF⟩ := isHomogeneousOfDegree_one_iff.mp h1 x y
  refine ⟨F, hF, fun G hG ↦ ?_⟩
  obtain ⟨T, hT⟩ := isHomogeneousOfDegree_one_iff.mp h1 0 x
  let φ : CantorPowTwo ≃ᵢ CantorPowTwo := (T.trans (G.trans F.symm)).trans T.symm
  have hφ0 : φ 0 = 0 := by
    change T.symm (F.symm (G (T 0))) = 0
    rw [hT, hG, ← hF, F.symm_apply_apply, ← hT, T.symm_apply_apply]
  refine IsometryEquiv.ext fun z ↦ ?_
  have hz := DFunLike.congr_fun (hfix0 φ hφ0) (T.symm z)
  change T.symm (F.symm (G (T (T.symm z)))) = T.symm z at hz
  rw [T.apply_symm_apply] at hz; exact F.symm_apply_eq.mp (T.symm.injective hz)

/-- `CantorPowTwo` is a Boolean metric space. -/
theorem isBooleanMetricSpace_cantorPowTwo : IsBooleanMetricSpace CantorPowTwo :=
  (isBooleanMetricSpace_iff_isZ2Normable_and_isUniquelyHomogeneousOfDegree_one CantorPowTwo).mpr
    ⟨isZ2Normable_cantorPowTwo, isUniquelyHomogeneousOfDegree_one_cantorPowTwo⟩

/-- The characteristic vector `e_n` of `{n}` in `CantorPowTwo`. -/
def CantorPowTwo.basisVec (n : ℕ) : CantorPowTwo := ⟨fun k ↦ if k = n then 1 else 0⟩

/-- The characteristic vector `e'_n` of `{n}ᶜ` in `CantorPowTwo`. -/
def CantorPowTwo.complBasisVec (n : ℕ) : CantorPowTwo := ⟨fun k ↦ if k = n then 0 else 1⟩

@[simp, grind =] theorem CantorPowTwo.basisVec_val (n k : ℕ) :
    (CantorPowTwo.basisVec n).val k = if k = n then 1 else 0 := rfl

@[simp, grind =] theorem CantorPowTwo.complBasisVec_val (n k : ℕ) :
    (CantorPowTwo.complBasisVec n).val k = if k = n then 0 else 1 := rfl

/-- `e'_n = const 1 - e_n` in `CantorPowTwo`. -/
theorem CantorPowTwo.complBasisVec_eq_constOne_sub (n : ℕ) :
    CantorPowTwo.complBasisVec n = ⟨fun _ ↦ 1⟩ - CantorPowTwo.basisVec n := by
  ext k; by_cases hkn : k = n <;> simp [hkn]

/-- `‖e_n‖ = 2⁻¹ ^ n` in `CantorPowTwo`. -/
theorem CantorPowTwo.norm_basisVec (n : ℕ) : ‖CantorPowTwo.basisVec n‖ = (2 : ℝ)⁻¹ ^ n := by
  rw [CantorPowTwo.norm_eq, tsum_eq_single n]
  · simp [show (1 : ZMod 2) ≠ 0 by decide]
  · intro k hk; simp [hk]

/-- `‖e'_0‖ = 1` in `CantorPowTwo`. -/
theorem CantorPowTwo.norm_complBasisVec_zero : ‖CantorPowTwo.complBasisVec 0‖ = 1 := by
  have h1 := (cantor_summable (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
    (CantorPowTwo.complBasisVec 0).val).sum_add_tsum_nat_add 1
  have h0 : (∑ i ∈ Finset.range 1,
      if (CantorPowTwo.complBasisVec 0).val i = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ ^ i) = 0 := by simp
  have htail : (∑' k : ℕ, if (CantorPowTwo.complBasisVec 0).val (k + 1) = 0 then (0 : ℝ)
      else (2 : ℝ)⁻¹ ^ (k + 1)) = 1 := by
    rw [show (fun k : ℕ ↦ if (CantorPowTwo.complBasisVec 0).val (k + 1) = 0 then (0 : ℝ)
        else (2 : ℝ)⁻¹ ^ (k + 1)) = fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) from funext fun k ↦ by
      simp [show (1 : ZMod 2) ≠ 0 by decide]]
    simpa using two_inv_tail_eq 0
  rw [CantorPowTwo.norm_eq, ← h1, h0, htail, zero_add]

/-- `CantorPowTwo` is not isosceles-free (`‖e₀‖ = 1 = ‖e'₀‖`). -/
theorem not_isIsoscelesFree_cantorPowTwo : ¬ IsIsoscelesFree CantorPowTwo := by
  rw [isIsoscelesFree_iff_injective_norm]; intro hinj
  have heq : CantorPowTwo.basisVec 0 = CantorPowTwo.complBasisVec 0 := hinj <| by
    rw [CantorPowTwo.norm_basisVec 0, pow_zero, CantorPowTwo.norm_complBasisVec_zero]
  have h0 := congrArg (fun x : CantorPowTwo ↦ x.val 0) heq; simp at h0

/-- `e₁` is a midpoint of `0` and `e'₀` in `CantorPowTwo`. -/
theorem CantorPowTwo.isMidpoint_basisVec_one :
    dist 0 (CantorPowTwo.basisVec 1) = 1 / 2 ∧
      dist (CantorPowTwo.basisVec 1) (CantorPowTwo.complBasisVec 0) = 1 / 2 := by
  refine ⟨by rw [dist_zero_left, CantorPowTwo.norm_basisVec 1, pow_one, one_div], ?_⟩
  rw [dist_eq_norm, CantorPowTwo.norm_eq]
  have hdiff : (CantorPowTwo.basisVec 1 - CantorPowTwo.complBasisVec 0).val =
      fun k ↦ if k < 2 then 0 else 1 := by
    ext k; rcases k with _ | _ | k <;> simp [show (0 : ZMod 2) - 1 = 1 by decide]
  rw [hdiff, cantor_series_split_at (by positivity) (by norm_num) _ 2]
  have hhead : ∑ i ∈ Finset.range 2,
      (if (if i < 2 then (0 : ZMod 2) else 1) = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ ^ i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [Finset.mem_range.mp hi]
  have htail : (∑' k : ℕ, if (if k + 3 < 2 then (0 : ZMod 2) else 1) = 0 then (0 : ℝ)
      else (2 : ℝ)⁻¹ ^ (k + 3)) = 1 / 4 := by
    rw [show (fun k : ℕ ↦ if (if k + 3 < 2 then (0 : ZMod 2) else 1) = 0 then (0 : ℝ)
        else (2 : ℝ)⁻¹ ^ (k + 3)) = fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 3) from funext fun k ↦ by
      simp [show ¬ (k + 3 < 2) by omega, show (1 : ZMod 2) ≠ 0 by decide], two_inv_tail_eq 2]
    norm_num
  have h2 : (if (if (2 : ℕ) < 2 then (0 : ZMod 2) else 1) = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ ^ 2) =
      1 / 4 := by simp [show (1 : ZMod 2) ≠ 0 by decide]; norm_num
  rw [hhead, h2, htail]; norm_num

/-- `0` and `e₀` have no midpoint in `CantorPowTwo`. -/
theorem CantorPowTwo.no_midpoint_zero_basisVec_zero :
    ¬ ∃ m : CantorPowTwo, dist 0 m = 1 / 2 ∧ dist m (CantorPowTwo.basisVec 0) = 1 / 2 := by
  rintro ⟨m, hm0, hm1⟩
  have h1 : ∀ f : ℕ → ZMod 2, f 0 ≠ 0 →
      (1 : ℝ) ≤ ∑' n : ℕ, if f n = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ ^ n := fun f hf0 ↦ by
    have hs :=
      (cantor_summable (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num) f).sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, hf0, ↓reduceIte, pow_zero] at hs
    have hnn : 0 ≤ ∑' k : ℕ, if f (k + 1) = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ ^ (k + 1) :=
      tsum_nonneg fun k ↦ ite_nonneg le_rfl (by positivity)
    linarith
  rcases zmod2_eq_zero_or_one (m.val 0) with h0 | h1m
  · have hge := h1 (m - CantorPowTwo.basisVec 0).val (by simp [h0])
    rw [← CantorPowTwo.norm_eq, ← dist_eq_norm] at hge; linarith
  · have hge := h1 m.val (by simp [h1m])
    rw [← CantorPowTwo.norm_eq, ← dist_zero_left] at hge; linarith

/-- `CantorPowTwo` is not $2$-homogeneous. -/
theorem not_isHomogeneousOfDegree_two_cantorPowTwo :
    ¬ IsHomogeneousOfDegree CantorPowTwo 2 := by
  intro h2; classical
  let e0 := CantorPowTwo.basisVec 0; let e0' := CantorPowTwo.complBasisVec 0
  have he0_ne : (0 : CantorPowTwo) ≠ e0 := fun h ↦ by
    have hv := congrArg (fun x : CantorPowTwo ↦ x.val 0) h; simp [e0] at hv
  have he0'_ne : (0 : CantorPowTwo) ≠ e0' := fun h ↦ by
    have hv := congrArg (fun x : CantorPowTwo ↦ x.val 1) h; simp [e0'] at hv
  have hd_eq : dist (0 : CantorPowTwo) e0 = dist (0 : CantorPowTwo) e0' := by
    rw [dist_zero_left, dist_zero_left, CantorPowTwo.norm_basisVec 0, pow_zero,
      CantorPowTwo.norm_complBasisVec_zero]
  let f : ({(0 : CantorPowTwo), e0} : Set CantorPowTwo) ≃ᵢ
      ({(0 : CantorPowTwo), e0'} : Set CantorPowTwo) :=
    { toFun := fun a ↦ if (a : CantorPowTwo) = 0 then ⟨0, Set.mem_insert 0 {e0'}⟩
        else ⟨e0', Set.mem_insert_of_mem 0 (Set.mem_singleton e0')⟩
      invFun := fun b ↦ if (b : CantorPowTwo) = 0 then ⟨0, Set.mem_insert 0 {e0}⟩
        else ⟨e0, Set.mem_insert_of_mem 0 (Set.mem_singleton e0)⟩
      left_inv := fun ⟨_, ha⟩ ↦ Subtype.ext <| by
        rcases ha with rfl | ha
        · simp
        · rw [Set.mem_singleton_iff] at ha; subst ha; simp [he0_ne.symm, he0'_ne.symm]
      right_inv := fun ⟨_, hb⟩ ↦ Subtype.ext <| by
        rcases hb with rfl | hb
        · simp
        · rw [Set.mem_singleton_iff] at hb; subst hb; simp [he0_ne.symm, he0'_ne.symm]
      isometry_toFun := Isometry.of_dist_eq fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ by
        rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
        · simp
        · rw [Set.mem_singleton_iff] at h₂; subst h₂
          simp only [Subtype.dist_eq, ite_true, he0_ne.symm, ite_false, hd_eq]
        · rw [Set.mem_singleton_iff] at h₁; subst h₁
          simp only [Subtype.dist_eq, he0_ne.symm, ite_false, ite_true, dist_comm, hd_eq]
        · rw [Set.mem_singleton_iff] at h₁ h₂; subst h₁; subst h₂; simp [he0_ne.symm] }
  obtain ⟨F, hF⟩ := h2 {(0 : CantorPowTwo), e0} {(0 : CantorPowTwo), e0'} f
    ((Set.finite_singleton e0).insert 0) ((Set.ncard_insert_le _ _).trans (by simp))
  have hF0 : F 0 = 0 := by simpa [f] using hF ⟨0, Set.mem_insert 0 {e0}⟩
  have hFe0 : F e0 = e0' := by
    simpa [f, he0_ne.symm] using hF ⟨e0, Set.mem_insert_of_mem 0 (Set.mem_singleton e0)⟩
  obtain ⟨hm0, hm1⟩ := CantorPowTwo.isMidpoint_basisVec_one
  refine CantorPowTwo.no_midpoint_zero_basisVec_zero ⟨F.symm (CantorPowTwo.basisVec 1), ?_, ?_⟩
  · calc dist (0 : CantorPowTwo) (F.symm (CantorPowTwo.basisVec 1))
        = dist (F 0) (F (F.symm (CantorPowTwo.basisVec 1))) := (F.dist_eq _ _).symm
      _ = dist (0 : CantorPowTwo) (CantorPowTwo.basisVec 1) := by rw [hF0, F.apply_symm_apply]
      _ = 1 / 2 := hm0
  · change dist (F.symm (CantorPowTwo.basisVec 1)) e0 = 1 / 2
    calc dist (F.symm (CantorPowTwo.basisVec 1)) e0
        = dist (F (F.symm (CantorPowTwo.basisVec 1))) (F e0) := (F.dist_eq _ _).symm
      _ = dist (CantorPowTwo.basisVec 1) e0' := by rw [F.apply_symm_apply, hFe0]
      _ = 1 / 2 := hm1

end Cantor2

/-! ### Example: Ternary Cantor space and its completion -/

section Cantor3

/-- The additive norm on `FinsetVec ℕ` with weights `r n = 3⁻¹ ^ n`. -/
noncomputable def ternaryCantorNorm : AddGroupNorm (FinsetVec ℕ) :=
  additiveNorm (fun n : ℕ ↦ (3 : ℝ)⁻¹ ^ n) fun _ ↦ by positivity

@[simp, grind =] theorem ternaryCantorNorm_apply (u : FinsetVec ℕ) :
    ternaryCantorNorm u = ∑ n ∈ u.supp, (3 : ℝ)⁻¹ ^ n := rfl

/-- The dense homogeneous isosceles-free subspace `2^{(ℕ)}` of the ternary Cantor space. -/
abbrev TernaryCantorSub : Type := Z2NormedSpace ℕ ternaryCantorNorm

/-- The Cantor space `2^ℕ` equipped with the ternary metric `∑' n, |x n - y n| * 3⁻¹ ^ n`. -/
@[ext] structure CantorPowThree where
  /-- Underlying `ZMod 2`-valued sequence. -/
  val : ℕ → ZMod 2

/-- Additive commutative group structure on `CantorPowThree`. -/
instance : AddCommGroup CantorPowThree :=
  (Equiv.mk CantorPowThree.val CantorPowThree.mk (fun _ ↦ rfl) (fun _ ↦ rfl)).addCommGroup

/-- `ZMod 2`-vector space structure on `CantorPowThree`. -/
instance : Module (ZMod 2) CantorPowThree where
  smul c x := ⟨fun n ↦ c * x.val n⟩
  one_smul _ := CantorPowThree.ext (funext fun _ ↦ one_mul _)
  mul_smul _ _ _ := CantorPowThree.ext (funext fun _ ↦ mul_assoc _ _ _)
  smul_zero _ := CantorPowThree.ext (funext fun _ ↦ mul_zero _)
  smul_add _ _ _ := CantorPowThree.ext (funext fun _ ↦ mul_add _ _ _)
  add_smul _ _ _ := CantorPowThree.ext (funext fun _ ↦ add_mul _ _ _)
  zero_smul _ := CantorPowThree.ext (funext fun _ ↦ zero_mul _)

@[simp, grind =] theorem CantorPowThree.val_zero (n : ℕ) : (0 : CantorPowThree).val n = 0 := rfl
@[simp, grind =] theorem CantorPowThree.val_add (x y : CantorPowThree) (n : ℕ) :
    (x + y).val n = x.val n + y.val n := rfl
@[simp, grind =] theorem CantorPowThree.val_neg (x : CantorPowThree) (n : ℕ) :
    (-x).val n = -x.val n := rfl
@[simp, grind =] theorem CantorPowThree.val_sub (x y : CantorPowThree) (n : ℕ) :
    (x - y).val n = x.val n - y.val n := rfl
@[simp, grind =] theorem CantorPowThree.val_smul (c : ZMod 2) (x : CantorPowThree) (n : ℕ) :
    (c • x).val n = c * x.val n := rfl

/-- Normed additive commutative group structure on `CantorPowThree`. -/
noncomputable instance : NormedAddCommGroup CantorPowThree :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ∑' n : ℕ, if x.val n = 0 then (0 : ℝ) else (3 : ℝ)⁻¹ ^ n
      map_zero' := by simp
      add_le' := fun x y ↦ cantor_add_le (by positivity) (by norm_num) x.val y.val
      neg' := fun x ↦ by simp
      eq_zero_of_map_eq_zero' := fun x hx ↦ CantorPowThree.ext (funext fun n ↦
        cantor_eq_zero_of_tsum_eq_zero (by norm_num) (by norm_num) hx n) }

/-- Explicit series formula for the norm on `CantorPowThree`. -/
theorem CantorPowThree.norm_eq (x : CantorPowThree) :
    ‖x‖ = ∑' n : ℕ, if x.val n = 0 then (0 : ℝ) else (3 : ℝ)⁻¹ ^ n := rfl

/-- Explicit series formula for the distance on `CantorPowThree`. -/
theorem CantorPowThree.dist_eq (x y : CantorPowThree) :
    dist x y = ∑' n : ℕ, if x.val n = y.val n then (0 : ℝ) else (3 : ℝ)⁻¹ ^ n := by
  rw [dist_eq_norm, CantorPowThree.norm_eq]
  exact tsum_congr fun n ↦ by simp [CantorPowThree.val_sub, sub_eq_zero]

/-- `CantorPowThree` is compact. -/
instance CantorPowThree.compactSpace : CompactSpace CantorPowThree := by
  refine compactSpace_of_cantor_surj (r := (3 : ℝ)⁻¹) (by norm_num)
    (fun b ↦ ⟨fun n ↦ if b n then 1 else 0⟩)
    (fun x ↦ ⟨fun n ↦ x.val n ≠ 0, CantorPowThree.ext (funext fun n ↦ by
      rcases zmod2_eq_zero_or_one (x.val n) with h | h <;> simp [h])⟩)
    fun b₁ b₂ N hb ↦ by
      rw [dist_eq_norm, CantorPowThree.norm_eq]
      exact cantor_tail_bound (by positivity) (by norm_num) fun n hn ↦ by
        simp [CantorPowThree.val_sub, hb n hn]

/-- `CantorPowThree` is complete. -/
instance CantorPowThree.completeSpace : CompleteSpace CantorPowThree :=
  completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete

/-- Canonical isometric embedding of `TernaryCantorSub` into `CantorPowThree`. -/
noncomputable def ternaryCantorIncl : IsometryEmbedding TernaryCantorSub CantorPowThree where
  toFun u := ⟨fun n ↦ if n ∈ u.toFinsetVec.supp then 1 else 0⟩
  isometry_toFun :=
    cantor_incl_isometry CantorPowThree.val (3 : ℝ)⁻¹ (fun _ ↦ by positivity)
      CantorPowThree.norm_eq CantorPowThree.val_sub _ (fun _ _ ↦ rfl)

@[simp, grind =] theorem ternaryCantorIncl_apply (u : TernaryCantorSub) (n : ℕ) :
    (ternaryCantorIncl u).val n = if n ∈ u.toFinsetVec.supp then 1 else 0 := rfl

/-- The embedding `ternaryCantorIncl` has dense range in `CantorPowThree`. -/
theorem denseRange_ternaryCantorIncl : DenseRange ternaryCantorIncl :=
  cantor_incl_denseRange CantorPowThree.val (3 : ℝ)⁻¹ (by norm_num) (by norm_num)
    CantorPowThree.norm_eq CantorPowThree.val_sub ternaryCantorIncl (fun _ _ ↦ rfl)

/-- Isometric equivalence `UniformSpace.Completion TernaryCantorSub ≃ᵢ CantorPowThree`. -/
noncomputable def completionTernaryCantorEquiv :
    UniformSpace.Completion TernaryCantorSub ≃ᵢ CantorPowThree :=
  ⟨Equiv.ofBijective (UniformSpace.Completion.extension ternaryCantorIncl)
      (by exact ⟨ternaryCantorIncl.isometry.completion_extension.injective,
        surjective_completion_extension ternaryCantorIncl denseRange_ternaryCantorIncl⟩),
    by exact ternaryCantorIncl.isometry.completion_extension⟩

@[simp, grind =] theorem completionTernaryCantorEquiv_coe (u : TernaryCantorSub) :
    completionTernaryCantorEquiv (u : UniformSpace.Completion TernaryCantorSub) =
      ternaryCantorIncl u :=
  UniformSpace.Completion.extension_coe ternaryCantorIncl.isometry.uniformContinuous u

private lemma cantorPowThree_norm_lt_of_first_diff {x y : CantorPowThree} {n₀ : ℕ}
    (hlt : ∀ n < n₀, x.val n = y.val n) (hx0 : x.val n₀ = 0) (hy1 : y.val n₀ = 1) :
    ‖x‖ < ‖y‖ := by
  have hsx := cantor_summable (r := (3 : ℝ)⁻¹) (by positivity) (by norm_num) x.val
  rw [CantorPowThree.norm_eq, CantorPowThree.norm_eq,
    cantor_series_split_at (by positivity) (by norm_num) x.val n₀,
    cantor_series_split_at (by positivity) (by norm_num) y.val n₀]
  have hhead : ∑ n ∈ Finset.range n₀, (if x.val n = 0 then (0 : ℝ) else (3 : ℝ)⁻¹ ^ n) =
      ∑ n ∈ Finset.range n₀, (if y.val n = 0 then (0 : ℝ) else (3 : ℝ)⁻¹ ^ n) :=
    Finset.sum_congr rfl fun n hn ↦ by simp [hlt n (Finset.mem_range.mp hn)]
  have hgeom : Summable (fun k : ℕ ↦ (3 : ℝ)⁻¹ ^ (k + (n₀ + 1))) := by
    simpa [pow_add] using (summable_geometric_of_lt_one (by positivity)
      (by norm_num : (3 : ℝ)⁻¹ < 1)).mul_right ((3 : ℝ)⁻¹ ^ (n₀ + 1))
  have hx_tail : (∑' k : ℕ, if x.val (k + (n₀ + 1)) = 0 then (0 : ℝ)
      else (3 : ℝ)⁻¹ ^ (k + (n₀ + 1))) ≤ (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ n₀ :=
    (((summable_nat_add_iff (n₀ + 1)).mpr hsx).tsum_le_tsum
      (fun k ↦ by split_ifs <;> [positivity; exact le_rfl]) hgeom).trans_eq
      ((cantor_pow_tail_sum (by positivity) (by norm_num) n₀).trans (by rw [pow_succ']; ring))
  have hy_nn : 0 ≤ ∑' k : ℕ, if y.val (k + (n₀ + 1)) = 0 then (0 : ℝ)
      else (3 : ℝ)⁻¹ ^ (k + (n₀ + 1)) := tsum_nonneg fun k ↦ ite_nonneg le_rfl (by positivity)
  have hpow_pos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ n₀ := by positivity
  simp only [hhead, hx0, ↓reduceIte, hy1, show (1 : ZMod 2) ≠ 0 by decide]; linarith

/-- The norm on `CantorPowThree` is injective. -/
theorem CantorPowThree.injective_norm : Function.Injective (norm : CantorPowThree → ℝ) := by
  intro x y hnorm; by_contra hne
  obtain ⟨n₀, hlt, hn₀_ne⟩ := exists_first_diff fun h ↦ hne (CantorPowThree.ext h)
  rcases zmod2_eq_zero_or_one (x.val n₀) with hx0 | hx1
  · exact absurd hnorm (cantorPowThree_norm_lt_of_first_diff hlt hx0
      ((zmod2_eq_zero_or_one (y.val n₀)).resolve_left fun h ↦ hn₀_ne (hx0.trans h.symm))).ne
  · exact absurd hnorm.symm (cantorPowThree_norm_lt_of_first_diff (fun n hn ↦ (hlt n hn).symm)
      ((zmod2_eq_zero_or_one (y.val n₀)).resolve_right fun h ↦ hn₀_ne (hx1.trans h.symm)) hx1).ne

/-- `ternaryCantorNorm` is injective. -/
theorem ternaryCantorNorm_injective : Function.Injective ternaryCantorNorm := by
  intro u v huv
  have hincl : ‖ternaryCantorIncl ⟨u⟩‖ = ‖ternaryCantorIncl ⟨v⟩‖ := by
    have h0 : (0 : CantorPowThree) = ternaryCantorIncl 0 := by
      ext n; simp only [CantorPowThree.val_zero, ternaryCantorIncl_apply]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_empty n)).symm
    rw [← dist_zero_right (ternaryCantorIncl ⟨u⟩), ← dist_zero_right (ternaryCantorIncl ⟨v⟩), h0,
      ternaryCantorIncl.dist_eq, ternaryCantorIncl.dist_eq, dist_zero_right, dist_zero_right,
      Z2NormedSpace.norm_eq, Z2NormedSpace.norm_eq]
    exact huv
  exact congrArg Z2NormedSpace.toFinsetVec
    (ternaryCantorIncl.injective (CantorPowThree.injective_norm hincl))

/-- `TernaryCantorSub` is isosceles-free. -/
instance TernaryCantorSub.isIsoscelesFree : IsIsoscelesFree TernaryCantorSub :=
  Z2NormedSpace.isIsoscelesFree_of_injective ternaryCantorNorm_injective

/-- `TernaryCantorSub` is ultrahomogeneous. -/
theorem TernaryCantorSub.isUltrahomogeneous : IsUltrahomogeneous TernaryCantorSub :=
  Z2NormedSpace.isUltrahomogeneous_of_injective ternaryCantorNorm_injective

/-- `CantorPowThree` is isosceles-free. -/
instance CantorPowThree.isIsoscelesFree : IsIsoscelesFree CantorPowThree :=
  isIsoscelesFree_iff_injective_norm.mpr CantorPowThree.injective_norm

/-- `CantorPowThree` is $1$-homogeneous. -/
theorem CantorPowThree.isHomogeneousOfDegree_one : IsHomogeneousOfDegree CantorPowThree 1 :=
  ((isZ2Normable_iff_exists_normedAddCommGroup CantorPowThree).mpr
    ⟨CantorPowThree, inferInstance, inferInstance,
      ⟨IsometryEquiv.refl _⟩⟩).isHomogeneousOfDegree_one

/-- `CantorPowThree` is ultrahomogeneous. -/
theorem CantorPowThree.isUltrahomogeneous : IsUltrahomogeneous CantorPowThree :=
  IsIsoscelesFree.isUltrahomogeneous CantorPowThree.isHomogeneousOfDegree_one

/-- `CantorPowThree` is a Boolean metric space. -/
theorem isBooleanMetricSpace_cantorPowThree : IsBooleanMetricSpace CantorPowThree :=
  IsIsoscelesFree.isBooleanMetricSpace CantorPowThree.isHomogeneousOfDegree_one

end Cantor3

end Papers.arxiv_2305_03163
