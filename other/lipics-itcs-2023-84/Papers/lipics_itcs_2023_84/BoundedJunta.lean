module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett and Jiapeng Zhang, "Fractional
   Certificates for Bounded Functions", lipics-itcs-2023-84, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.84. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Bonami
public import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import Mathlib.Logic.Function.DependsOn
public import Papers.lipics_itcs_2023_84.IntegralityGap
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Function Junta Approximation

This module proves the bounded-function DFKO-style junta theorem used to eliminate the `log n`
factor in Section 5 of "Fractional Certificates for Bounded Functions" (`lipics-itcs-2023-84`):

* `totalInfluence_le_degree`: any `[0, 1]`-valued degree-`d` function satisfies `I[f] ≤ d`.
* `sum_abs_derivative_le_two_mul_sq_degree`: by Lemma 14 (`bs_le_four_mul_sq_degree`), the `L_1`
  gradient norm satisfies `∑_i |D_i f(x)| ≤ 2 d^2` pointwise on the cube.
* `half_sum_totalInfluence_update`: querying coordinate `i` reduces the expected total influence by
  `Inf_i[f]`.
* `dfko_junta_approx`: any `[0, 1]`-valued degree-`d` function `f` is within `L_2`-error `δ` of a
  `[0, 1]`-valued degree-`d` `J`-junta `g` with `#J ≤ 256 * d * max(d, 1)^8 * 9^d / (min δ 1)^3`
  (independent of `n`) and `Inf_i[g] ≤ Inf_i[f]`.
-/

public section

namespace Papers.lipics_itcs_2023_84

open Cslib Cslib.BitString Cslib.QueryComplexity Finset
open scoped BigOperators

theorem totalInfluence_le_degree {n d : ℕ} {f : BitString n → ℝ}
    (hf : IsBoundedCube f) (hdeg : HasDegreeLe f d) :
    totalInfluence f ≤ (d : ℝ) := by
  classical
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
  have hmem := (mem_lowDegree_iff_fourierCoeff_eq_zero).mp hdeg
  have h1 : ∑ S : Finset (Fin n), (#S : ℝ) * fourierCoeff f S ^ 2 ≤
      ∑ S : Finset (Fin n), (d : ℝ) * fourierCoeff f S ^ 2 := by
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : #S ≤ d
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (sq_nonneg _)
    · have hlt : d < #S := Nat.lt_of_not_ge hS
      rw [hmem S hlt]
      simp
  have h2 : ∑ S : Finset (Fin n), (d : ℝ) * fourierCoeff f S ^ 2 =
      (d : ℝ) * 𝔼 x : BitString n, f x ^ 2 := by
    rw [← Finset.mul_sum, ← expect_sq_eq_sum_fourierCoeff_sq]
  have h3 : 𝔼 x : BitString n, f x ^ 2 ≤ 1 := by
    refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
    have hx0 := (hf x).1
    have hx1 := (hf x).2
    nlinarith
  exact h1.trans (h2.trans_le (mul_le_of_le_one_right (Nat.cast_nonneg d) h3))

theorem derivative_hasDegreeLe {n d : ℕ} {f : BitString n → ℝ} (hdeg : HasDegreeLe f d)
    (i : Fin n) : HasDegreeLe (derivative i f) d := by
  classical
  rw [hasDegreeLe_iff, mem_lowDegree_iff_fourierCoeff_eq_zero] at hdeg ⊢
  intro T hT
  rw [fourierCoeff_derivative]
  split_ifs with hi
  · rfl
  · refine hdeg (insert i T) ?_
    rw [Finset.card_insert_of_notMem hi]
    omega

theorem abs_derivative_eq_half_abs_diff_flip {n : ℕ} (f : BitString n → ℝ) (i : Fin n)
    (x : BitString n) :
    |derivative i f x| = |f x - f (flipBlock {i} x)| / 2 := by
  unfold derivative
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  cases hxi : x i
  · have h0 : Function.update x i false = x := by
      funext j
      by_cases h : j = i
      · subst h; simp [hxi]
      · simp [h]
    have h1 : Function.update x i true = flipBlock {i} x := by
      funext j
      by_cases h : j = i
      · subst h
        rw [Function.update_self, flipBlock_apply_of_mem (Finset.mem_singleton_self j), hxi]
        rfl
      · simp [h, flipBlock_apply_of_notMem]
    rw [h0, h1]
  · have h0 : Function.update x i false = flipBlock {i} x := by
      funext j
      by_cases h : j = i
      · subst h
        rw [Function.update_self, flipBlock_apply_of_mem (Finset.mem_singleton_self j), hxi]
        rfl
      · simp [h, flipBlock_apply_of_notMem]
    have h1 : Function.update x i true = x := by
      funext j
      by_cases h : j = i
      · subst h; simp [hxi]
      · simp [h]
    rw [h0, h1, abs_sub_comm]

theorem sum_abs_derivative_le_two_mul_sq_degree {n d : ℕ} {f : BitString n → ℝ}
    (hf : IsBoundedCube f) (hdeg : HasDegreeLe f d) (x : BitString n) :
    ∑ i : Fin n, |derivative i f x| ≤ 2 * (d : ℝ) ^ 2 := by
  classical
  let F : Finset (Block n) := Finset.univ.image (fun i : Fin n => ({i} : Block n))
  have hF_disj : (F : Set (Block n)).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.mp hB₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨i₂, _, rfl⟩
    have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
    exact Finset.disjoint_singleton.mpr hi
  have hsum_eq : ∑ i : Fin n, |f x - f (flipBlock {i} x)| =
      ∑ B ∈ F, |f x - f (flipBlock B x)| := by
    symm
    refine Finset.sum_image fun i₁ _ i₂ _ heq => ?_
    exact Finset.singleton_injective heq
  have hle_bsAt : ∑ B ∈ F, |f x - f (flipBlock B x)| ≤ bsAt f x :=
    sum_abs_sub_le_bsAt f x hF_disj
  have hle_bs := (bsAt_le_bs f x).trans (bs_le_four_mul_sq_degree hf hdeg)
  have hderiv : ∑ i : Fin n, |derivative i f x| =
      (∑ i : Fin n, |f x - f (flipBlock {i} x)|) / 2 := by
    rw [Finset.sum_congr rfl fun i _ => abs_derivative_eq_half_abs_diff_flip f i x, sum_div]
  rw [hderiv, hsum_eq]
  linarith

theorem half_sum_totalInfluence_update {n : ℕ} (f : BitString n → ℝ) (i : Fin n) :
    (totalInfluence (fun y => f (Function.update y i false)) +
        totalInfluence (fun y => f (Function.update y i true))) / 2 =
      totalInfluence f - influence i f := by
  classical
  let f0 : BitString n → ℝ := fun y => f (Function.update y i false)
  let f1 : BitString n → ℝ := fun y => f (Function.update y i true)
  have huf : ∀ y : BitString n, Function.update (Function.update y i false) i false =
      Function.update y i false := fun y => by
    funext k; by_cases hk : k = i <;> simp [hk]
  have hut : ∀ y : BitString n, Function.update (Function.update y i true) i true =
      Function.update y i true := fun y => by
    funext k; by_cases hk : k = i <;> simp [hk]
  have huf' : ∀ y : BitString n, Function.update (Function.update y i false) i true =
      Function.update y i true := fun y => by
    funext k; by_cases hk : k = i <;> simp [hk]
  have hut' : ∀ y : BitString n, Function.update (Function.update y i true) i false =
      Function.update y i false := fun y => by
    funext k; by_cases hk : k = i <;> simp [hk]
  have hi0 : influence i f0 = 0 := by
    have hd : ∀ y, derivative i f0 y = 0 := fun y => by
      simp [derivative, f0, huf]
    simp [influence, hd]
  have hi1 : influence i f1 = 0 := by
    have hd : ∀ y, derivative i f1 y = 0 := fun y => by
      simp [derivative, f1, hut]
    simp [influence, hd]
  have hj_eq : ∀ j : Fin n, j ≠ i →
      (influence j f0 + influence j f1) / 2 = influence j f := by
    intro j hj
    have hd0 : ∀ y, derivative j f0 y = derivative j f (Function.update y i false) := fun y => by
      simp only [derivative, f0, Function.update_comm hj.symm]
    have hd1 : ∀ y, derivative j f1 y = derivative j f (Function.update y i true) := fun y => by
      simp only [derivative, f1, Function.update_comm hj.symm]
    simp only [influence, hd0, hd1]
    have hpt : ∀ y : BitString n,
        derivative j f (Function.update y i false) ^ 2 +
          derivative j f (Function.update y i true) ^ 2 =
        derivative j f y ^ 2 + derivative j f (Function.update y i (!y i)) ^ 2 := by
      intro y
      cases hy : y i
      · have hufy : Function.update y i false = y := by
          funext k; by_cases hk : k = i <;> simp [hk, hy]
        simp [hufy]
      · have huty : Function.update y i true = y := by
          funext k; by_cases hk : k = i <;> simp [hk, hy]
        simp [huty, add_comm]
    have hswap : (𝔼 y : BitString n, derivative j f (Function.update y i (!y i)) ^ 2) =
        𝔼 y : BitString n, derivative j f y ^ 2 := by
      let e : BitString n ≃ BitString n :=
        { toFun := fun y => Function.update y i (!y i)
          invFun := fun y => Function.update y i (!y i)
          left_inv := fun y => by
            funext k
            by_cases hk : k = i
            · subst hk; simp
            · simp [hk]
          right_inv := fun y => by
            funext k
            by_cases hk : k = i
            · subst hk; simp
            · simp [hk] }
      exact Fintype.expect_equiv e (fun y => derivative j f (e y) ^ 2)
        (fun y => derivative j f y ^ 2) (fun _ => rfl)
    calc
      ((𝔼 y : BitString n, derivative j f (Function.update y i false) ^ 2) +
          (𝔼 y : BitString n, derivative j f (Function.update y i true) ^ 2)) / 2
          = (𝔼 y : BitString n, (derivative j f (Function.update y i false) ^ 2 +
              derivative j f (Function.update y i true) ^ 2)) / 2 := by
            rw [← Finset.expect_add_distrib]
      _ = (𝔼 y : BitString n, (derivative j f y ^ 2 +
            derivative j f (Function.update y i (!y i)) ^ 2)) / 2 := by
            simp_rw [hpt]
      _ = ((𝔼 y : BitString n, derivative j f y ^ 2) +
            (𝔼 y : BitString n, derivative j f (Function.update y i (!y i)) ^ 2)) / 2 := by
            rw [Finset.expect_add_distrib]
      _ = 𝔼 y : BitString n, derivative j f y ^ 2 := by rw [hswap]; ring
  have hsum_split : ∀ φ : Fin n → ℝ,
      (∑ j : Fin n, φ j) = φ i + ∑ j ∈ Finset.univ.erase i, φ j := fun φ =>
    (Finset.add_sum_erase Finset.univ φ (Finset.mem_univ i)).symm
  change (totalInfluence f0 + totalInfluence f1) / 2 = totalInfluence f - influence i f
  unfold totalInfluence
  rw [hsum_split (fun j => influence j f0), hsum_split (fun j => influence j f1),
    hsum_split (fun j => influence j f), hi0, hi1, zero_add, zero_add,
    ← Finset.sum_add_distrib, sum_div]
  have hrest : ∑ j ∈ Finset.univ.erase i, (influence j f0 + influence j f1) / 2 =
      ∑ j ∈ Finset.univ.erase i, influence j f :=
    Finset.sum_congr rfl fun j hj => hj_eq j (Finset.mem_erase.mp hj).1
  rw [hrest]
  ring

private theorem sq_expect_le_expect_sq {n : ℕ} (φ : BitString n → ℝ) :
    (𝔼 x : BitString n, φ x) ^ 2 ≤ 𝔼 x : BitString n, φ x ^ 2 := by
  set μ : ℝ := 𝔼 y : BitString n, φ y
  have h0 : 0 ≤ 𝔼 x : BitString n, (φ x - μ) ^ 2 :=
    Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hid : (𝔼 x : BitString n, (φ x - μ) ^ 2) = (𝔼 x : BitString n, φ x ^ 2) - μ ^ 2 := by
    have hexp : ∀ x : BitString n, (φ x - μ) ^ 2 = φ x ^ 2 - 2 * μ * φ x + μ ^ 2 := fun x => by
      ring
    simp_rw [hexp, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
    change (𝔼 x : BitString n, φ x ^ 2) - 2 * μ * μ + μ ^ 2 = _
    ring
  linarith

/-- **DFKO bounded-function junta approximation**: every `[0, 1]`-valued degree-`d` function `f`
is within `L_2`-error `min δ 1` of a `[0, 1]`-valued degree-`d` `J`-junta `g` (given explicitly by
averaging outside `J`) with `#J ≤ d / τ` (completely independent of `n`) and
`Inf_i[g] ≤ Inf_i[f]`. -/
theorem dfko_junta_approx {n d : ℕ} {f : BitString n → ℝ}
    (hf : IsBoundedCube f) (hdeg : HasDegreeLe f d) {δ : ℝ} (hδ : 0 < δ) :
    let d₁ : ℝ := max (d : ℝ) 1
    let δ₀ : ℝ := min δ 1
    let τ : ℝ := δ₀ ^ 3 / (256 * d₁ ^ 8 * (9 : ℝ) ^ d)
    let J : Finset (Fin n) := @Finset.filter _ (fun i => τ ≤ influence i f)
      (Classical.decPred _) Finset.univ
    let g : BitString n → ℝ := fun x => 𝔼 z : BitString n, f (J.piecewise x z)
    DependsOn g (J : Set (Fin n)) ∧
      IsBoundedCube g ∧
      HasDegreeLe g d ∧
      (#J : ℝ) ≤ (d : ℝ) / τ ∧
      𝔼 x : BitString n, (f x - g x) ^ 2 ≤ δ₀ ∧
      ∀ i : Fin n, influence i g ≤ influence i f := by
  classical
  dsimp only
  set d₁ : ℝ := max (d : ℝ) 1
  set δ₀ : ℝ := min δ 1
  set τ : ℝ := δ₀ ^ 3 / (256 * d₁ ^ 8 * (9 : ℝ) ^ d)
  let J : Finset (Fin n) := @Finset.filter _ (fun i => τ ≤ influence i f)
    (Classical.decPred _) Finset.univ
  let g : BitString n → ℝ := fun x => 𝔼 z : BitString n, f (J.piecewise x z)
  have hd₁ : 1 ≤ d₁ := le_max_right _ _
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  have hτ_pos : 0 < τ := by positivity
  have hg_dep : DependsOn g (J : Set (Fin n)) := fun x y hxy =>
    Finset.expect_congr rfl fun z _ => by
      rw [J.piecewise_congr (fun i hi => hxy i (Finset.mem_coe.2 hi)) (fun _ _ => rfl)]
  have hg_bd : IsBoundedCube g := fun x =>
    ⟨Finset.expect_nonneg fun z _ => (hf (J.piecewise x z)).1,
     Finset.expect_le Finset.univ_nonempty fun z _ => (hf (J.piecewise x z)).2⟩
  have hg_deg : HasDegreeLe g d := by
    rw [hasDegreeLe_iff, mem_lowDegree_iff_fourierCoeff_eq_zero]
    intro S hS
    rw [fourierCoeff_expect_piecewise]
    split_ifs with hSJ
    · exact (mem_lowDegree_iff_fourierCoeff_eq_zero).mp hdeg S hS
    · rfl
  have hJ_card : (#J : ℝ) ≤ (d : ℝ) / τ := by
    rw [le_div_iff₀ hτ_pos]
    calc
      (#J : ℝ) * τ = ∑ _i ∈ J, τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ J, influence i f :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin n, influence i f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => influence_nonneg i f
      _ = totalInfluence f := rfl
      _ ≤ (d : ℝ) := totalInfluence_le_degree hf hdeg
  have hinf_le : ∀ i : Fin n, influence i g ≤ influence i f := by
    intro i
    rw [influence_eq_sum_fourierCoeff_sq, influence_eq_sum_fourierCoeff_sq]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [fourierCoeff_expect_piecewise]
    split_ifs <;> simp [sq_nonneg]
  refine ⟨hg_dep, hg_bd, hg_deg, hJ_card, ?_, hinf_le⟩
  let h : BitString n → ℝ := fun x => f x - g x
  have hh_deg : HasDegreeLe h d := Submodule.sub_mem _ hdeg hg_deg
  have hfc_eq_of_not_sub : ∀ S : Finset (Fin n), ¬S ⊆ J → fourierCoeff h S = fourierCoeff f S := by
    intro S hnot
    change fourierCoeff (fun x => f x - g x) S = fourierCoeff f S
    rw [fourierCoeff_sub, fourierCoeff_expect_piecewise]
    simp [hnot]
  have hh_inf_eq : ∀ i ∉ J, influence i h = influence i f := by
    intro i hi
    rw [influence_eq_sum_fourierCoeff_sq, influence_eq_sum_fourierCoeff_sq]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
    have hnotSub : ¬S ⊆ J := fun hsub => hi (hsub hiS)
    rw [hfc_eq_of_not_sub S hnotSub]
  have hh_inf_lt : ∀ i ∉ J, influence i h ≤ τ := by
    intro i hi
    rw [hh_inf_eq i hi]
    have hnot : ¬τ ≤ influence i f := fun hle => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    linarith
  let Jc : Finset (Fin n) := Finset.univ.filter fun i => i ∉ J
  let Iout : ℝ := ∑ i ∈ Jc, influence i h
  have hIout_nonneg : 0 ≤ Iout := Finset.sum_nonneg fun i _ => influence_nonneg i h
  have hl2_le_Iout : 𝔼 x : BitString n, (f x - g x) ^ 2 ≤ Iout := by
    rw [expect_sub_expect_piecewise_sq f J]
    have hsub : ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2 ≤
        ∑ i ∈ Jc, ∑ S with i ∈ S, fourierCoeff h S ^ 2 := by
      have hterm : ∀ S : Finset (Fin n),
          (if ¬S ⊆ J then fourierCoeff f S ^ 2 else 0) ≤
          ∑ i ∈ Jc, (if i ∈ S then fourierCoeff h S ^ 2 else 0) := by
        intro S
        by_cases hSJ : S ⊆ J
        · simp only [hSJ, not_true_eq_false, ↓reduceIte]
          exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        · simp only [hSJ, not_false_eq_true, ↓reduceIte]
          obtain ⟨i₀, hi₀S, hi₀J⟩ := Finset.not_subset.mp hSJ
          have hi₀Jc : i₀ ∈ Jc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀J⟩
          calc
            fourierCoeff f S ^ 2 = (if i₀ ∈ S then fourierCoeff h S ^ 2 else 0) := by
              simp [hi₀S, hfc_eq_of_not_sub S hSJ]
            _ ≤ ∑ i ∈ Jc, (if i ∈ S then fourierCoeff h S ^ 2 else 0) :=
              Finset.single_le_sum (f := fun i => if i ∈ S then fourierCoeff h S ^ 2 else 0)
                (fun i _ => by split_ifs <;> positivity) hi₀Jc
      calc
        ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2
            = ∑ S : Finset (Fin n), (if ¬S ⊆ J then fourierCoeff f S ^ 2 else 0) := by
              rw [Finset.sum_filter]
        _ ≤ ∑ S : Finset (Fin n), ∑ i ∈ Jc, (if i ∈ S then fourierCoeff h S ^ 2 else 0) :=
            Finset.sum_le_sum fun S _ => hterm S
        _ = ∑ i ∈ Jc, ∑ S : Finset (Fin n), (if i ∈ S then fourierCoeff h S ^ 2 else 0) :=
            Finset.sum_comm
        _ = ∑ i ∈ Jc, ∑ S with i ∈ S, fourierCoeff h S ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_filter]
    refine hsub.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => (influence_eq_sum_fourierCoeff_sq i h).symm
  by_cases hIout0 : Iout = 0
  · rw [hIout0] at hl2_le_Iout
    exact hl2_le_Iout.trans hδ₀_pos.le
  · have hIout_pos : 0 < Iout := lt_of_le_of_ne hIout_nonneg (Ne.symm hIout0)
    have hJc_ne : Jc.Nonempty := by
      by_contra hJc_e
      rw [Finset.not_nonempty_iff_eq_empty] at hJc_e
      simp [Iout, hJc_e] at hIout0
    let M : BitString n → ℝ := fun x =>
      (Jc.image fun i => |derivative i h x|).max' (Finset.image_nonempty.mpr hJc_ne)
    have hM_nonneg : ∀ x, 0 ≤ M x := fun x => by
      rcases hJc_ne with ⟨i₀, hi₀⟩
      have hle : |derivative i₀ h x| ≤ M x :=
        Finset.le_max' (Jc.image fun i => |derivative i h x|) _
          (Finset.mem_image_of_mem (fun i => |derivative i h x|) hi₀)
      exact (abs_nonneg _).trans hle
    have hsum_deriv_h : ∀ x : BitString n, ∑ i ∈ Jc, |derivative i h x| ≤ 4 * d₁ ^ 2 := by
      intro x
      have hsub_le : ∑ i ∈ Jc, |derivative i h x| ≤ ∑ i : Fin n, |derivative i h x| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
      have hderiv_sub : ∀ i : Fin n, derivative i h x = derivative i f x - derivative i g x :=
        fun i => by simp only [derivative, h]; ring
      have htri : ∑ i : Fin n, |derivative i h x| ≤
          (∑ i : Fin n, |derivative i f x|) + ∑ i : Fin n, |derivative i g x| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hderiv_sub i]
        exact abs_sub _ _
      have hf_bd := sum_abs_derivative_le_two_mul_sq_degree hf hdeg x
      have hg_bd' := sum_abs_derivative_le_two_mul_sq_degree hg_bd hg_deg x
      have hd_sq : (d : ℝ) ^ 2 ≤ d₁ ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg d) (le_max_left _ _) 2
      linarith
    have hIout_le_M : Iout ≤ 4 * d₁ ^ 2 * 𝔼 x : BitString n, M x := by
      have hpt : ∀ x : BitString n, ∑ i ∈ Jc, derivative i h x ^ 2 ≤ 4 * d₁ ^ 2 * M x := by
        intro x
        calc
          ∑ i ∈ Jc, derivative i h x ^ 2
              = ∑ i ∈ Jc, |derivative i h x| * |derivative i h x| := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← sq_abs, sq]
          _ ≤ ∑ i ∈ Jc, |derivative i h x| * M x := by
                refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
                  (Finset.le_max' (Jc.image fun j => |derivative j h x|) _
                    (Finset.mem_image_of_mem (fun j => |derivative j h x|) hi)) (abs_nonneg _)
          _ = (∑ i ∈ Jc, |derivative i h x|) * M x := by rw [← Finset.sum_mul]
          _ ≤ 4 * d₁ ^ 2 * M x := mul_le_mul_of_nonneg_right (hsum_deriv_h x) (hM_nonneg x)
      calc
        Iout = 𝔼 x : BitString n, ∑ i ∈ Jc, derivative i h x ^ 2 := by
            simp only [Iout, influence, Finset.expect_sum_comm]
        _ ≤ 𝔼 x : BitString n, (4 * d₁ ^ 2 * M x) := Finset.expect_le_expect fun x _ => hpt x
        _ = 4 * d₁ ^ 2 * 𝔼 x : BitString n, M x := by rw [← Finset.mul_expect]
    have hEM4 : (𝔼 x : BitString n, M x) ^ 4 ≤ 𝔼 x : BitString n, M x ^ 4 := by
      have h1 : (𝔼 x : BitString n, M x) ^ 2 ≤ 𝔼 x : BitString n, M x ^ 2 :=
        sq_expect_le_expect_sq M
      have h2 : (𝔼 x : BitString n, M x ^ 2) ^ 2 ≤ 𝔼 x : BitString n, (M x ^ 2) ^ 2 :=
        sq_expect_le_expect_sq (fun x => M x ^ 2)
      calc
        (𝔼 x : BitString n, M x) ^ 4 = ((𝔼 x : BitString n, M x) ^ 2) ^ 2 := by ring
        _ ≤ (𝔼 x : BitString n, M x ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ ≤ 𝔼 x : BitString n, (M x ^ 2) ^ 2 := h2
        _ = 𝔼 x : BitString n, M x ^ 4 := by refine Finset.expect_congr rfl fun x _ => by ring
    have hM4_le_sum : ∀ x : BitString n, M x ^ 4 ≤ ∑ i ∈ Jc, derivative i h x ^ 4 := by
      intro x
      have hmem := Finset.max'_mem (Jc.image fun i => |derivative i h x|)
        (Finset.image_nonempty.mpr hJc_ne)
      rcases Finset.mem_image.mp hmem with ⟨i₀, hi₀, hi₀_eq⟩
      calc
        M x ^ 4 = |derivative i₀ h x| ^ 4 := by
            dsimp only [M]
            rw [← hi₀_eq]
        _ = derivative i₀ h x ^ 4 := by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        _ ≤ ∑ i ∈ Jc, derivative i h x ^ 4 :=
              Finset.single_le_sum (f := fun i => derivative i h x ^ 4)
                (fun i _ => by positivity) hi₀
    have hBonami_sum : 𝔼 x : BitString n, M x ^ 4 ≤ 9 ^ d * τ * Iout := by
      calc
        𝔼 x : BitString n, M x ^ 4
            ≤ 𝔼 x : BitString n, ∑ i ∈ Jc, derivative i h x ^ 4 :=
              Finset.expect_le_expect fun x _ => hM4_le_sum x
        _ = ∑ i ∈ Jc, 𝔼 x : BitString n, derivative i h x ^ 4 := Finset.expect_sum_comm _ _ _
        _ ≤ ∑ i ∈ Jc, 9 ^ d * (influence i h) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact expect_pow_four_le (derivative_hasDegreeLe hh_deg i)
        _ ≤ ∑ i ∈ Jc, 9 ^ d * (τ * influence i h) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiJ : i ∉ J := (Finset.mem_filter.mp hi).2
              have hle_τ := hh_inf_lt i hiJ
              rw [sq]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hle_τ (influence_nonneg i h)) (by positivity)
        _ = 9 ^ d * τ * Iout := by
              simp_rw [← mul_assoc, ← Finset.mul_sum, Iout]
    have hpow4 : Iout ^ 4 ≤ (4 * d₁ ^ 2) ^ 4 * (9 ^ d * τ * Iout) := by
      calc
        Iout ^ 4 ≤ (4 * d₁ ^ 2 * 𝔼 x : BitString n, M x) ^ 4 :=
            pow_le_pow_left₀ hIout_nonneg hIout_le_M 4
        _ = (4 * d₁ ^ 2) ^ 4 * (𝔼 x : BitString n, M x) ^ 4 := by ring
        _ ≤ (4 * d₁ ^ 2) ^ 4 * 𝔼 x : BitString n, M x ^ 4 :=
            mul_le_mul_of_nonneg_left hEM4 (by positivity)
        _ ≤ (4 * d₁ ^ 2) ^ 4 * (9 ^ d * τ * Iout) :=
            mul_le_mul_of_nonneg_left hBonami_sum (by positivity)
    have hpow3 : Iout ^ 3 ≤ δ₀ ^ 3 := by
      have hmul_le : Iout ^ 3 * Iout ≤ δ₀ ^ 3 * Iout := by
        calc
          Iout ^ 3 * Iout = Iout ^ 4 := by ring
          _ ≤ (4 * d₁ ^ 2) ^ 4 * (9 ^ d * τ * Iout) := hpow4
          _ = δ₀ ^ 3 * Iout := by dsimp only [τ]; field_simp; ring
      exact le_of_mul_le_mul_right hmul_le hIout_pos
    have hIout_le_δ : Iout ≤ δ₀ := by
      by_contra hlt
      push Not at hlt
      have hlt3 : δ₀ ^ 3 < Iout ^ 3 := pow_lt_pow_left₀ hlt hδ₀_pos.le (by norm_num)
      linarith
    exact hl2_le_Iout.trans hIout_le_δ

end Papers.lipics_itcs_2023_84
