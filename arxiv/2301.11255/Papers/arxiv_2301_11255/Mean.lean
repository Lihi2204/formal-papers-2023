module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255v4,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11255.Defs
public import Mathlib.Data.Fintype.Pi

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Bornology

/-!
# Følner Boxes, Cesàro Means, Density Bounds, and the $\mathbb{Z}^3$ Property-$(\star)$ Witness

Formalizes the three-dimensional property-$(\star)$ witness (Example 1.5), symmetric Følner boxes
$B_n = \{-n, \dots, n\}^d$, the Cesàro mean on $\mathbb{Z}^d$, and Proposition 2.7 (box-sum
density estimates, mean $1 / |F|$, and equal cardinality of tiles sharing a bounded co-tile) from
Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon, *Periodicity of joint co-tiles in
$\mathbb{Z}^d$* (`arXiv:2301.11255v4`, Discrete Analysis 2024:13).

## Main declarations

- `exampleStarF1`, `exampleStarF2`, `exampleStarCoTile`, `exampleStar_hasPropertyStar`,
  `exampleStar_isJointCoTile`, `exampleStar_isKPeriodicSet`.
- `zdBox`, `HasMean`, `HasMean.unique`.
- `abs_card_mul_sum_zdBox_sub_const_mul_card_le`, `abs_card_mul_sum_zdBox_sub_card_le`,
  `card_zdBox_sub_sandwich_of_finsetIndConv_eq_one`,
  `not_literal_zdBox_sub_sandwich_const_half`.
- `hasMean_div_card_of_finsetIndConv_eq_const`, `hasMean_inv_card_of_finsetIndConv_eq_one`,
  `card_eq_of_finsetIndConv_eq_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255v4`):
- **Section 1**: Example 1.5 (`main.tex:293-298`).
- **Section 2**: Definition 2.3 and Eq. (3) (`main.tex:383-395`), Proposition 2.7 and Eq. (6)
  (`main.tex:428-440`).

## Formalization Notes

- **Eq. (6) in Proposition 2.7 (Section 2, `arXiv:2301.11255v4`, `main.tex:428-440`)**: With
  $C = |F|(\max f - \min f)$, centering the two-sided box-sum inequality at $|B_{n - n_0}|$ fails
  when $\sup f - \inf f$ is small relative to $1/|F|$ (for $d = 1$, $F = \{0, 1\} \subseteq B_1$,
  $n_0 = 1$, $n = 2$, and $f \equiv 1/2$, one has $\mathbf{1}_F * f = 1$ and $C = 0$, whereas
  $|F| \sum_{w \in B_2} f(w) = 5 > 3 = |B_1|$; see `not_literal_zdBox_sub_sandwich_const_half`).
  The inequality holds with $C = |F|(\sup f - \inf f)$ centered at $|B_n|$
  (`abs_card_mul_sum_zdBox_sub_card_le`) and holds centered at $|B_{n - n_0}|$ with
  $C = |F| \sup |f|$ (`card_zdBox_sub_sandwich_of_finsetIndConv_eq_one`). Both yield mean $1/|F|$
  and `|F₁| = |F₂|` unconditionally.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function Filter

/-! ### 1. Three-dimensional witness for property `(⋆)` (Example 1.5) -/

section ExampleStar

/-- First concrete tile `F₁ = {(0,0,0), (1,0,0), (0,1,0), (1,1,0)} ⊆ ℤ^3` in the three-dimensional
witness for property `(⋆)`. -/
def exampleStarF1 : Finset (Fin 3 → ℤ) := {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0]}
theorem exampleStarF1_def :
    exampleStarF1 = ({![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0]} : Finset (Fin 3 → ℤ)) := by
  rfl

/-- Second concrete tile `F₂ = {(0,0,0), (1,0,1), (0,1,1), (1,1,1)} ⊆ ℤ^3` in the three-dimensional
witness for property `(⋆)`. -/
def exampleStarF2 : Finset (Fin 3 → ℤ) := {![0, 0, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]}
theorem exampleStarF2_def :
    exampleStarF2 = ({![0, 0, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]} : Finset (Fin 3 → ℤ)) := by
  rfl

/-- Periodic joint co-tile `2ℤ × 2ℤ × ℤ ⊆ ℤ^3` for `(exampleStarF1, exampleStarF2)`. -/
def exampleStarCoTile : Set (Fin 3 → ℤ) := {x : Fin 3 → ℤ | 2 ∣ x 0 ∧ 2 ∣ x 1}
theorem exampleStarCoTile_def : exampleStarCoTile = {x : Fin 3 → ℤ | 2 ∣ x 0 ∧ 2 ∣ x 1} := by rfl
@[simp, grind =]
theorem mem_exampleStarCoTile_iff {x : Fin 3 → ℤ} :
    x ∈ exampleStarCoTile ↔ 2 ∣ x 0 ∧ 2 ∣ x 1 := by exact Iff.rfl

private theorem zero_eq_vec3 : (0 : Fin 3 → ℤ) = ![0, 0, 0] := by ext i; fin_cases i <;> rfl

private theorem mem_puncturedTile_quad {a b c : Fin 3 → ℤ} {u : Fin 3 → ℤ}
    (hu : u ∈ puncturedTile ({![0, 0, 0], a, b, c} : Finset (Fin 3 → ℤ))) :
    u = a ∨ u = b ∨ u = c := by
  rcases mem_puncturedTile_iff.mp hu with ⟨huF, hune⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at huF
  exact huF.elim (fun h ↦ (hune (h.trans zero_eq_vec3.symm)).elim) id

/-- The pair `(exampleStarF1, exampleStarF2)` in `ℤ^3` satisfies `HasPropertyStar`. -/
theorem exampleStar_hasPropertyStar :
    HasPropertyStar (d := 3) ![exampleStarF1, exampleStarF2] := by
  rw [hasPropertyStar_iff]
  refine ⟨isIndependentTileTuple_iff.mpr ⟨Fin.forall_fin_two.mpr
      ⟨by simp [zero_eq_vec3, exampleStarF1_def], by simp [zero_eq_vec3, exampleStarF2_def]⟩,
      fun v hv ↦ Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_⟩, ?_⟩
  · have hv0 := mem_puncturedTile_quad (exampleStarF1_def ▸ hv 0)
    have hv1 := mem_puncturedTile_quad (exampleStarF2_def ▸ hv 1)
    rw [Fin.sum_univ_two] at hg
    have hg2 : g 0 * v 0 2 + g 1 * v 1 2 = 0 := by
      simpa [Pi.add_apply, Pi.smul_apply] using congrFun hg 2
    have hv0_2 : v 0 2 = 0 := by rcases hv0 with h | h | h <;> rw [h] <;> rfl
    have hv1_2 : v 1 2 = 1 := by rcases hv1 with h | h | h <;> rw [h] <;> rfl
    rw [hv0_2, hv1_2] at hg2
    have hg1_zero : g 1 = 0 := by omega
    have hg0_zero : g 0 = 0 := (smul_eq_zero.mp (by simpa [hg1_zero] using hg)).resolve_right
      (mem_puncturedTile_iff.mp (hv 0)).2
    fin_cases j <;> assumption
  · intro v w hv hw hspan i hi
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi); subst hi0
    have hv0 := mem_puncturedTile_quad (exampleStarF1_def ▸ hv 0)
    have hw0 := mem_puncturedTile_quad (exampleStarF1_def ▸ hw 0)
    have hv1 := mem_puncturedTile_quad (exampleStarF2_def ▸ hv 1)
    let vr : Fin 2 → Fin 3 → ℝ := fun j k ↦ (v j k : ℝ)
    let wr : Fin 2 → Fin 3 → ℝ := fun j k ↦ (w j k : ℝ)
    have hw0_mem : wr 0 ∈ Submodule.span ℝ {vr 0, vr 1} := by
      have hrange : Set.range vr = {vr 0, vr 1} := by
        ext x; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
          Set.mem_singleton_iff]; tauto
      rw [← hrange]; change wr 0 ∈ Submodule.span ℝ (Set.range fun j k ↦ (v j k : ℝ))
      rw [hspan]; exact Submodule.subset_span ⟨0, rfl⟩
    obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.mp hw0_mem
    have hc0 := congrFun hc 0; have hc1 := congrFun hc 1; have hc2 := congrFun hc 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vr, wr] at hc0 hc1 hc2
    have hv0_2 : (v 0 2 : ℝ) = 0 := by rcases hv0 with h | h | h <;> rw [h] <;> norm_num
    have hw0_2 : (w 0 2 : ℝ) = 0 := by rcases hw0 with h | h | h <;> rw [h] <;> norm_num
    have hv1_2 : (v 1 2 : ℝ) = 1 := by rcases hv1 with h | h | h <;> rw [h] <;> norm_num
    rw [hv0_2, hw0_2, hv1_2] at hc2
    have hc1_zero : c₁ = 0 := by linarith
    rw [hc1_zero, zero_mul, add_zero] at hc0 hc1
    by_contra hne
    rcases hv0 with h | h | h <;> rcases hw0 with g | g | g
    all_goals first | exact hne (h.trans g.symm) |
      (rw [h, g] at hc0 hc1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero,
        Int.cast_one] at hc0 hc1; linarith)

private theorem isCoTile_mod2_quad (z00 z10 z01 z11 : ℤ) :
    IsCoTile
      (({![0, 0, z00], ![1, 0, z10], ![0, 1, z01], ![1, 1, z11]} : Finset (Fin 3 → ℤ)) :
        Set (Fin 3 → ℤ)) exampleStarCoTile := by
  rw [isCoTile_coe_iff_existsUnique_mem]; intro x
  let z : ℤ := if x 0 % 2 = 0 then (if x 1 % 2 = 0 then z00 else z01)
    else (if x 1 % 2 = 0 then z10 else z11)
  have hr₀ : x 0 % 2 = 0 ∨ x 0 % 2 = 1 := by omega
  have hr₁ : x 1 % 2 = 0 ∨ x 1 % 2 = 1 := by omega
  refine ⟨![x 0 % 2, x 1 % 2, z], ⟨?_, ⟨⟨x 0 / 2, by simp [Pi.sub_apply]; omega⟩,
    ⟨x 1 / 2, by simp [Pi.sub_apply]; omega⟩⟩⟩, fun y ⟨hyF, hxy⟩ ↦ ?_⟩
  · rcases hr₀ with h0 | h0 <;> rcases hr₁ with h1 | h1 <;>
      dsimp only [z] <;> rw [h0, h1] <;> simp
  · rcases mem_exampleStarCoTile_iff.mp hxy with ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩⟩
    simp only [Pi.sub_apply] at hk₀ hk₁
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyF
    rcases hyF with rfl | rfl | rfl | rfl
    all_goals
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hk₀ hk₁
      ext i; fin_cases i <;> (dsimp [z]; omega)

/-- `exampleStarCoTile` (`2ℤ × 2ℤ × ℤ`) is a joint co-tile for
`(exampleStarF1, exampleStarF2)`. -/
theorem exampleStar_isJointCoTile :
    IsJointCoTile (fun j : Fin 2 ↦ (![exampleStarF1, exampleStarF2] j : Set (Fin 3 → ℤ)))
      exampleStarCoTile :=
  isJointCoTile_iff.mpr <| Fin.forall_fin_two.mpr
    ⟨by simpa [exampleStarF1_def] using isCoTile_mod2_quad 0 0 0 0,
      by simpa [exampleStarF2_def] using isCoTile_mod2_quad 0 1 1 1⟩

/-- `exampleStarCoTile` (`2ℤ × 2ℤ × ℤ`) is `3`-periodic in `ℤ^3`. -/
theorem exampleStar_isKPeriodicSet : IsKPeriodicSet 3 exampleStarCoTile := by
  let L : AddSubgroup (Fin 3 → ℤ) :=
    { carrier := exampleStarCoTile, zero_mem' := ⟨dvd_zero 2, dvd_zero 2⟩
      add_mem' := fun ⟨h0, h1⟩ ⟨g0, g1⟩ ↦ ⟨dvd_add h0 g0, dvd_add h1 g1⟩
      neg_mem' := fun ⟨h0, h1⟩ ↦ ⟨dvd_neg.mpr h0, dvd_neg.mpr h1⟩ }
  refine ⟨L, (finiteIndex_iff_le_rank L).mp ?_, add_coe_eq_self_iff.mpr fun c l hl ↦
    ⟨fun hcl ↦ by have h := L.sub_mem hcl hl; rwa [add_sub_cancel_right] at h,
      fun hc ↦ L.add_mem hc hl⟩⟩
  have hle : (nsmulAddMonoidHom 2 : (Fin 3 → ℤ) →+ (Fin 3 → ℤ)).range ≤ L := by
    rintro _ ⟨x, rfl⟩; exact ⟨⟨x 0, by simp [two_mul]⟩, ⟨x 1, by simp [two_mul]⟩⟩
  have hfi : (nsmulAddMonoidHom 2 : (Fin 3 → ℤ) →+ (Fin 3 → ℤ)).range.FiniteIndex :=
    AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg (Fin 3 → ℤ) (by decide)
  exact AddSubgroup.finiteIndex_of_le hle

end ExampleStar

/-! ### 2. Følner boxes, Cesàro mean, and density/cardinality consequences -/

section FolnerBoxesAndMean

/-- The symmetric Følner cube `B_n = {-n, …, n}^d` in `ℤ^d`. -/
def zdBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)
theorem zdBox_def (d n : ℕ) :
    zdBox d n = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ) := by rfl
@[simp, grind =]
theorem mem_zdBox_iff {d n : ℕ} {v : Fin d → ℤ} :
    v ∈ zdBox d n ↔ ∀ i : Fin d, -(n : ℤ) ≤ v i ∧ v i ≤ (n : ℤ) := by simp [zdBox_def]

@[simp]
theorem card_zdBox (d n : ℕ) : (zdBox d n).card = (2 * n + 1) ^ d := by
  rw [zdBox_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]; congr 1; omega

theorem card_zdBox_pos (d n : ℕ) : 0 < (zdBox d n).card :=
  Finset.card_pos.mpr ⟨0, mem_zdBox_iff.mpr fun _ ↦ by simp only [Pi.zero_apply]; omega⟩

theorem zdBox_mono {d m n : ℕ} (h : m ≤ n) : zdBox d m ⊆ zdBox d n := fun _ hv ↦
  mem_zdBox_iff.mpr fun i ↦ by have := mem_zdBox_iff.mp hv i; omega

/-- Every finite subset `F : Finset (Fin d → ℤ)` is contained in `zdBox d n₀` for some
`n₀ : ℕ`. -/
theorem exists_subset_zdBox {d : ℕ} (F : Finset (Fin d → ℤ)) : ∃ n₀ : ℕ, F ⊆ zdBox d n₀ := by
  let n₀ : ℕ := (F.biUnion fun v ↦ Finset.univ.image fun i : Fin d ↦ (v i).natAbs).sup id
  refine ⟨n₀, fun v hv ↦ mem_zdBox_iff.mpr fun i ↦ ?_⟩
  have hle : (v i).natAbs ≤ n₀ := Finset.le_sup (f := id) <|
    Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  omega

/-- A bounded real-valued function `f : (Fin d → ℤ) → ℝ` **has mean** `m` if its Cesàro averages
over `B_n = zdBox d n` converge to `m` as `n → ∞`. -/
def HasMean {d : ℕ} (f : (Fin d → ℤ) → ℝ) (m : ℝ) : Prop :=
  Bornology.IsBounded (Set.range f) ∧
    Filter.Tendsto (fun n : ℕ ↦ ((zdBox d n).card : ℝ)⁻¹ * ∑ v ∈ zdBox d n, f v)
      Filter.atTop (nhds m)
theorem hasMean_def {d : ℕ} (f : (Fin d → ℤ) → ℝ) (m : ℝ) :
    HasMean f m = (Bornology.IsBounded (Set.range f) ∧
      Filter.Tendsto (fun n : ℕ ↦ ((zdBox d n).card : ℝ)⁻¹ * ∑ v ∈ zdBox d n, f v)
        Filter.atTop (nhds m)) := by rfl
@[simp, grind =]
theorem hasMean_iff {d : ℕ} {f : (Fin d → ℤ) → ℝ} {m : ℝ} :
    HasMean f m ↔ Bornology.IsBounded (Set.range f) ∧
      Filter.Tendsto (fun n : ℕ ↦ ((zdBox d n).card : ℝ)⁻¹ * ∑ v ∈ zdBox d n, f v)
        Filter.atTop (nhds m) := by exact Iff.rfl

/-- Uniqueness of the mean of a bounded function on `ℤ^d`. -/
theorem HasMean.unique {d : ℕ} {f : (Fin d → ℤ) → ℝ} {m₁ m₂ : ℝ}
    (h₁ : HasMean f m₁) (h₂ : HasMean f m₂) : m₁ = m₂ := tendsto_nhds_unique h₁.2 h₂.2

private theorem abs_card_mul_sum_zdBox_sub_core_le {d n n₀ : ℕ} (hn : n₀ ≤ n)
    {F : Finset (Fin d → ℤ)} (hF : F ⊆ zdBox d n₀) {g : (Fin d → ℤ) → ℝ} {c M : ℝ}
    (hM0 : 0 ≤ M) (hg : ∀ w, |g w| ≤ M) (hconv : ∀ z, ∑ y ∈ F, g (z - y) = c) :
    |(F.card : ℝ) * (∑ w ∈ zdBox d n, g w) - c * ((zdBox d (n - n₀)).card : ℝ)| ≤
      (F.card : ℝ) * M * ((zdBox d (n + n₀) \ zdBox d (n - n₀)).card : ℝ) := by
  have hdouble :
      (∑ z ∈ zdBox d (n + n₀), ∑ y ∈ F, if z - y ∈ zdBox d n then g (z - y) else 0) =
      (F.card : ℝ) * ∑ w ∈ zdBox d n, g w := by
    rw [Finset.sum_comm]
    have hinner : ∀ y ∈ F,
        (∑ z ∈ zdBox d (n + n₀), if z - y ∈ zdBox d n then g (z - y) else 0) =
          ∑ w ∈ zdBox d n, g w := fun y hy ↦ by
      rw [← Finset.sum_filter]; symm
      refine Finset.sum_bij (fun w _ ↦ w + y)
        (fun w hw ↦ Finset.mem_filter.mpr ⟨?_, (add_sub_cancel_right w y).symm ▸ hw⟩)
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun z hz ↦ ⟨z - y, (Finset.mem_filter.mp hz).2, sub_add_cancel z y⟩)
        (fun _ _ ↦ by rw [add_sub_cancel_right])
      exact mem_zdBox_iff.mpr fun i ↦ by
        have := mem_zdBox_iff.mp hw i; have := mem_zdBox_iff.mp (hF hy) i
        simp only [Pi.add_apply]; omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  rw [← hdouble, ← Finset.sum_sdiff (zdBox_mono (m := n - n₀) (n := n + n₀) (by omega))]
  have hcore :
      (∑ z ∈ zdBox d (n - n₀), ∑ y ∈ F, if z - y ∈ zdBox d n then g (z - y) else 0) =
      c * ((zdBox d (n - n₀)).card : ℝ) := by
    have h1 : ∀ z ∈ zdBox d (n - n₀),
        (∑ y ∈ F, if z - y ∈ zdBox d n then g (z - y) else 0) = c := fun z hz ↦ by
      refine (Finset.sum_congr rfl fun y hy ↦ ite_eq_left ?_).trans (hconv z)
      exact mem_zdBox_iff.mpr fun i ↦ by
        have := mem_zdBox_iff.mp hz i; have := mem_zdBox_iff.mp (hF hy) i
        simp only [Pi.sub_apply]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcore, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hz_le : ∀ z ∈ zdBox d (n + n₀) \ zdBox d (n - n₀),
      |∑ y ∈ F, if z - y ∈ zdBox d n then g (z - y) else 0| ≤ (F.card : ℝ) * M := fun z _ ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hy_le : (∑ y ∈ F, |if z - y ∈ zdBox d n then g (z - y) else 0|) ≤ ∑ _ ∈ F, M :=
      Finset.sum_le_sum fun y _ ↦ by split_ifs <;> [exact hg (z - y); simpa using hM0]
    simpa [Finset.sum_const, nsmul_eq_mul] using hy_le
  have hsum := Finset.sum_le_sum hz_le
  rw [Finset.sum_const, nsmul_eq_mul] at hsum; linarith

/-- **Box-sum density bound for constant indicator convolution** (`1_F * f = c`, `n > n₀`). -/
theorem abs_card_mul_sum_zdBox_sub_const_mul_card_le {d n₀ : ℕ} {F : Finset (Fin d → ℤ)}
    (hFne : F.Nonempty) (hF : F ⊆ zdBox d n₀) {f : (Fin d → ℤ) → ℝ}
    (hbdd : Bornology.IsBounded (Set.range f)) {c : ℝ}
    (hconv : finsetIndConv F f = fun _ ↦ c) {n : ℕ} (hn : n₀ < n) :
    |(F.card : ℝ) * (∑ w ∈ zdBox d n, f w) - c * ((zdBox d n).card : ℝ)| ≤
      (F.card : ℝ) * (sSup (Set.range f) - sInf (Set.range f)) *
        ((zdBox d (n + n₀) \ zdBox d (n - n₀)).card : ℝ) := by
  let a : ℝ := sInf (Set.range f); let b : ℝ := sSup (Set.range f)
  have hfa : ∀ w, a ≤ f w := fun w ↦ csInf_le hbdd.bddBelow ⟨w, rfl⟩
  have hfb : ∀ w, f w ≤ b := fun w ↦ le_csSup hbdd.bddAbove ⟨w, rfl⟩
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  let m : ℝ := c / (F.card : ℝ)
  have hc_eq : ∑ y ∈ F, f (0 - y) = c := congrFun hconv 0
  have ha_le_m : a ≤ m := (le_div_iff₀' hcard_pos).mpr <| by
    have h := Finset.sum_le_sum fun y (_ : y ∈ F) ↦ hfa (0 - y)
    rwa [Finset.sum_const, nsmul_eq_mul, hc_eq] at h
  have hm_le_b : m ≤ b := (div_le_iff₀' hcard_pos).mpr <| by
    have h := Finset.sum_le_sum fun y (_ : y ∈ F) ↦ hfb (0 - y)
    rwa [Finset.sum_const, nsmul_eq_mul, hc_eq] at h
  let g : (Fin d → ℤ) → ℝ := fun w ↦ f w - m
  have hcore := abs_card_mul_sum_zdBox_sub_core_le (n := n) (by omega) hF (g := g) (c := 0)
    (M := b - a) (by linarith)
    (fun w ↦ abs_le.mpr ⟨by have := hfa w; linarith, by have := hfb w; linarith⟩) fun z ↦ by
      have hz : ∑ y ∈ F, f (z - y) = c := congrFun hconv z
      simp only [g, Finset.sum_sub_distrib, hz, Finset.sum_const, nsmul_eq_mul, m]
      rw [mul_div_cancel₀ c hcard_pos.ne', sub_self]
  have hident : (F.card : ℝ) * (∑ w ∈ zdBox d n, f w) - c * ((zdBox d n).card : ℝ) =
      (F.card : ℝ) * (∑ w ∈ zdBox d n, g w) - 0 * ((zdBox d (n - n₀)).card : ℝ) := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, zero_mul,
      sub_zero, m]
    have : (F.card : ℝ) * (((zdBox d n).card : ℝ) * (c / (F.card : ℝ))) =
        c * ((zdBox d n).card : ℝ) := by field_simp [hcard_pos.ne']
    linarith
  rwa [hident]

private theorem nonempty_of_finsetIndConv_eq_one {Γ R : Type*} [AddCommGroup Γ] [Semiring R]
    [Nontrivial R] {F : Finset Γ} {f : Γ → R} (h : finsetIndConv F f = 1) : F.Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
  simpa using congrFun h 0

/-- **Box-sum density bound (`c = 1` specialization)** centered at `|B_n|`. -/
theorem abs_card_mul_sum_zdBox_sub_card_le {d n₀ : ℕ} {F : Finset (Fin d → ℤ)}
    (hF : F ⊆ zdBox d n₀) {f : (Fin d → ℤ) → ℝ}
    (hbdd : Bornology.IsBounded (Set.range f)) (hconv : finsetIndConv F f = 1)
    {n : ℕ} (hn : n₀ < n) :
    |(F.card : ℝ) * (∑ w ∈ zdBox d n, f w) - ((zdBox d n).card : ℝ)| ≤
      (F.card : ℝ) * (sSup (Set.range f) - sInf (Set.range f)) *
        ((zdBox d (n + n₀) \ zdBox d (n - n₀)).card : ℝ) := by
  simpa using abs_card_mul_sum_zdBox_sub_const_mul_card_le
    (nonempty_of_finsetIndConv_eq_one hconv) hF hbdd (c := 1) hconv hn

/-- **Two-sided box-sum sandwich centered at `|B_{n - n₀}|`** (`C = |F| sSup (range (|f ·|))`). -/
theorem card_zdBox_sub_sandwich_of_finsetIndConv_eq_one {d n₀ : ℕ} {F : Finset (Fin d → ℤ)}
    (hF : F ⊆ zdBox d n₀) {f : (Fin d → ℤ) → ℝ}
    (hbdd : Bornology.IsBounded (Set.range f)) (hconv : finsetIndConv F f = 1)
    {n : ℕ} (hn : n₀ < n) :
    let C : ℝ := (F.card : ℝ) * sSup (Set.range fun w ↦ |f w|)
    let rem : ℝ := ((zdBox d (n + n₀) \ zdBox d (n - n₀)).card : ℝ)
    ((zdBox d (n - n₀)).card : ℝ) - C * rem ≤ (F.card : ℝ) * ∑ w ∈ zdBox d n, f w ∧
      (F.card : ℝ) * ∑ w ∈ zdBox d n, f w ≤ ((zdBox d (n - n₀)).card : ℝ) + C * rem := by
  dsimp only; obtain ⟨L, hL⟩ := hbdd.bddBelow; obtain ⟨U, hU⟩ := hbdd.bddAbove
  have habs_bdd : BddAbove (Set.range fun w ↦ |f w|) := ⟨max |L| |U|, by
    rintro _ ⟨w, rfl⟩; have := hL ⟨w, rfl⟩; have := hU ⟨w, rfl⟩
    exact abs_le.mpr ⟨by have := neg_le_neg (le_max_left |L| |U|); have := neg_abs_le L; linarith,
      by have := le_abs_self U; have := le_max_right |L| |U|; linarith⟩⟩
  have h := abs_le.mp <| abs_card_mul_sum_zdBox_sub_core_le (n := n) (by omega) hF (g := f)
    (c := 1) ((abs_nonneg (f 0)).trans (le_csSup habs_bdd ⟨0, rfl⟩))
    (fun w ↦ le_csSup habs_bdd ⟨w, rfl⟩) (fun z ↦ congrFun hconv z)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Counterexample on genuine carriers (`d = 1`, `F = {0, 1} ⊆ B_1`, `f ≡ 1 / 2`, `n = 2 > 1`)
showing that centering at `|B_{n - n₀}|` with `C = |F| (sSup - sInf)` violates the upper bound. -/
theorem not_literal_zdBox_sub_sandwich_const_half :
    ∃ (F : Finset (Fin 1 → ℤ)) (f : (Fin 1 → ℤ) → ℝ),
      F ⊆ zdBox 1 1 ∧ Bornology.IsBounded (Set.range f) ∧ finsetIndConv F f = 1 ∧
      let C : ℝ := (F.card : ℝ) * (sSup (Set.range f) - sInf (Set.range f))
      let rem : ℝ := ((zdBox 1 (2 + 1) \ zdBox 1 (2 - 1)).card : ℝ)
      ((zdBox 1 (2 - 1)).card : ℝ) + C * rem < (F.card : ℝ) * ∑ w ∈ zdBox 1 2, f w := by
  let F : Finset (Fin 1 → ℤ) := {![0], ![1]}
  let f : (Fin 1 → ℤ) → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hF_card : F.card = 2 :=
    Finset.card_pair fun h ↦ by have := congrFun h 0; norm_num at this
  have hrange : Set.range f = {(1 / 2 : ℝ)} := by ext; simp [f]
  refine ⟨F, f, fun v hv ↦ mem_zdBox_iff.mpr fun i ↦ ?_, hrange ▸ Bornology.isBounded_singleton,
    by ext x; simp [finsetIndConv_apply, f, hF_card], ?_⟩
  · fin_cases i; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> norm_num
  · dsimp only; rw [hrange, csSup_singleton, csInf_singleton, sub_self, mul_zero, zero_mul,
      add_zero, card_zdBox, hF_card]
    simp only [f, Finset.sum_const, card_zdBox, nsmul_eq_mul]; norm_num

private theorem tendsto_one_add_div_two_mul_add_one_pow (d : ℕ) (s : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (1 + s / ((2 : ℝ) * (n : ℝ) + 1)) ^ d)
      Filter.atTop (nhds 1) := by
  have hdenom :
      Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  have hbase : Filter.Tendsto (fun n : ℕ ↦ 1 + s / ((2 : ℝ) * (n : ℝ) + 1))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hdenom)
  simpa using hbase.pow d

private theorem tendsto_card_zdBox_ratio_diff (d n₀ : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ ((zdBox d (n + n₀)).card : ℝ) / ((zdBox d n).card : ℝ) -
      ((zdBox d (n - n₀)).card : ℝ) / ((zdBox d n).card : ℝ)) Filter.atTop (nhds 0) := by
  have hadd :
      Filter.Tendsto (fun n : ℕ ↦ ((zdBox d (n + n₀)).card : ℝ) / ((zdBox d n).card : ℝ))
      Filter.atTop (nhds 1) :=
    (tendsto_one_add_div_two_mul_add_one_pow d (2 * (n₀ : ℝ))).congr fun n ↦ by
      rw [card_zdBox, card_zdBox]; push_cast; rw [← div_pow]; congr 1
      have hpos : (2 : ℝ) * (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]; ring
  have hsub :
      Filter.Tendsto (fun n : ℕ ↦ ((zdBox d (n - n₀)).card : ℝ) / ((zdBox d n).card : ℝ))
      Filter.atTop (nhds 1) := by
    refine (tendsto_one_add_div_two_mul_add_one_pow d (-(2 * (n₀ : ℝ)))).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    rw [card_zdBox, card_zdBox]; push_cast; rw [Nat.cast_sub hn, ← div_pow]; congr 1
    have hpos : (2 : ℝ) * (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]; ring
  simpa using hadd.sub hsub

/-- If a nonempty finite tile `F : Finset (Fin d → ℤ)` and a bounded function
`f : (Fin d → ℤ) → ℝ` satisfy `1_F * f = c`, then `f` has mean `c / |F|`. -/
theorem hasMean_div_card_of_finsetIndConv_eq_const {d : ℕ} {F : Finset (Fin d → ℤ)}
    (hFne : F.Nonempty) {f : (Fin d → ℤ) → ℝ} (hbdd : Bornology.IsBounded (Set.range f))
    {c : ℝ} (hconv : finsetIndConv F f = fun _ ↦ c) : HasMean f (c / (F.card : ℝ)) := by
  refine ⟨hbdd, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  obtain ⟨n₀, hF⟩ := exists_subset_zdBox F
  have hcardF_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  let D : ℝ := sSup (Set.range f) - sInf (Set.range f)
  have hlim_zero : Filter.Tendsto
      (fun n : ℕ ↦ D * (((zdBox d (n + n₀)).card : ℝ) / ((zdBox d n).card : ℝ) -
        ((zdBox d (n - n₀)).card : ℝ) / ((zdBox d n).card : ℝ))) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_card_zdBox_ratio_diff d n₀)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim_zero
  filter_upwards [Filter.eventually_gt_atTop n₀] with n hn
  rw [Real.dist_eq]
  have hbox_pos : (0 : ℝ) < ((zdBox d n).card : ℝ) := Nat.cast_pos.mpr (card_zdBox_pos d n)
  have hprod_pos : (0 : ℝ) < (F.card : ℝ) * ((zdBox d n).card : ℝ) :=
    mul_pos hcardF_pos hbox_pos
  have hsub : zdBox d (n - n₀) ⊆ zdBox d (n + n₀) := zdBox_mono (by omega)
  have hsdiff_card : ((zdBox d (n + n₀) \ zdBox d (n - n₀)).card : ℝ) =
      ((zdBox d (n + n₀)).card : ℝ) - ((zdBox d (n - n₀)).card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      Nat.cast_sub (Finset.card_le_card hsub)]
  have hdiv : |((zdBox d n).card : ℝ)⁻¹ * (∑ v ∈ zdBox d n, f v) - c / (F.card : ℝ)| =
      |(F.card : ℝ) * (∑ v ∈ zdBox d n, f v) - c * ((zdBox d n).card : ℝ)| /
        ((F.card : ℝ) * ((zdBox d n).card : ℝ)) := by
    rw [← abs_of_pos hprod_pos, ← abs_div]; congr 1
    field_simp [hcardF_pos.ne', hbox_pos.ne']
  rw [hdiv, div_le_iff₀ hprod_pos]
  refine (abs_card_mul_sum_zdBox_sub_const_mul_card_le hFne hF hbdd hconv hn).trans_eq ?_
  rw [hsdiff_card]; field_simp [hbox_pos.ne']; ring

/-- **Mean of a bounded co-tile function**: if `f : (Fin d → ℤ) → ℝ` is bounded and satisfies
`1_F * f = 1`, then `f` has mean `(|F| : ℝ)⁻¹`. -/
theorem hasMean_inv_card_of_finsetIndConv_eq_one {d : ℕ} {F : Finset (Fin d → ℤ)}
    {f : (Fin d → ℤ) → ℝ} (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : finsetIndConv F f = 1) : HasMean f (F.card : ℝ)⁻¹ := by
  simpa only [one_div] using hasMean_div_card_of_finsetIndConv_eq_const
    (nonempty_of_finsetIndConv_eq_one hconv) hbdd (c := 1) hconv

/-- **Equal-cardinality theorem**: if `F₁, F₂ : Finset (Fin d → ℤ)` both satisfy `1_{F_i} * f = 1`
for a common bounded function `f : (Fin d → ℤ) → ℝ`, then `F₁.card = F₂.card`. -/
theorem card_eq_of_finsetIndConv_eq_one {d : ℕ} {F₁ F₂ : Finset (Fin d → ℤ)}
    {f : (Fin d → ℤ) → ℝ} (hbdd : Bornology.IsBounded (Set.range f))
    (h₁ : finsetIndConv F₁ f = 1) (h₂ : finsetIndConv F₂ f = 1) : F₁.card = F₂.card :=
  Nat.cast_injective <| inv_injective <|
    (hasMean_inv_card_of_finsetIndConv_eq_one hbdd h₁).unique
      (hasMean_inv_card_of_finsetIndConv_eq_one hbdd h₂)

end FolnerBoxesAndMean

end Papers.arxiv_2301_11255
