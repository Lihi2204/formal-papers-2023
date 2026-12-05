module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Freddie Manners, Terence Tao,
   "Sumsets and entropy revisited", arXiv:2306.13403, https://arxiv.org/abs/2306.13403, DOI:
   https://doi.org/10.1002/rsa.21252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.EntropicRuzsaDistance
public import Papers.arxiv_2306_13403.AffineCoordSpace

import Papers.arxiv_2306_13403.RandomVariablesToSets
import Papers.arxiv_2306_13403.SmallEntropicDoubling

/-!
# Skew Dimension and a Result of Pálvölgyi and Zhelezov

This module formalizes Section 6 (Theorem 1.6 and Theorem 1.5) of Green–Manners–Tao,
*Sumsets and entropy revisited* (`arXiv:2306.13403`), establishing the bilinear and unary
Pálvölgyi–Zhelezov bounds for skew dimension.

## Main declarations

- `Papers.arxiv_2306_13403.exists_subsets_card_and_skewDim_le`: bilinear Pálvölgyi–Zhelezov
  theorem in `ℤᴰ` (`|A'| |B'| ≥ exp(-C d_ent(A, B)) |A| |B|` and
  `skewDim A', skewDim B' ≤ C d_ent(A, B)`).
- `Papers.arxiv_2306_13403.exists_subset_skewDim_le_of_addConst_le`: Pálvölgyi–Zhelezov theorem
  for subsets of an `AffineCoordSpace D` with doubling `σ[A] ≤ K` (`K ≥ 2`).

## Source correspondence

In `main.tex` (`arXiv:2306.13403`):
- Section 1.2 & Section 6, Theorem 1.6 (`\label{pz-actual}`, lines 292–294, 715–802):
  `exists_subsets_card_and_skewDim_le`.
- Section 1.2 & Section 6, Theorem 1.5 (`\label{pz-main}`, lines 283–286, 296, 715):
  `exists_subset_skewDim_le_of_addConst_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Pointwise Combinatorics.Additive
open Finset InformationTheory

namespace Papers.arxiv_2306_13403

section Section6MainProof

private lemma addSubgroup_eq_bot_of_finite_int (H : AddSubgroup ℤ) (H_fin : Finset ℤ)
    (hH : (H : Set ℤ) = (H_fin : Set ℤ)) : H = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  by_contra hx0
  have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ) * x) := fun n m hnm ↦ by
    have hmul : ((n : ℤ) - (m : ℤ)) * x = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hdiff | hxzero
    · exact Nat.cast_injective (sub_eq_zero.mp hdiff)
    · exact (hx0 hxzero).elim
  have hmem : ∀ n : ℕ, (n : ℤ) * x ∈ H_fin := fun n ↦ by
    have hnH : (n : ℤ) * x ∈ H := by
      simpa [zsmul_eq_mul] using H.zsmul_mem hx (n : ℤ)
    rw [← Finset.mem_coe, ← hH]
    exact hnH
  exact not_injective_infinite_finite (fun n : ℕ ↦ (⟨(n : ℤ) * x, hmem n⟩ : H_fin))
    fun n m hnm ↦ hinj (congrArg Subtype.val hnm)

private lemma uniformFinset_map_coord_apply {D : ℕ} {A : Finset (Fin D → ℤ)} (hA : A.Nonempty)
    (i₀ : Fin D) (n : ℤ) :
    let π : (Fin D → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀
    (PMF.uniformFinset A hA).map π n =
      (#(A.filter fun x ↦ x i₀ = n) : ℝ≥0∞) * (#A : ℝ≥0∞)⁻¹ := by
  intro π
  rw [PMF.map_apply, tsum_eq_sum (s := A) fun x hx ↦ by
      simp [(PMF.uniformFinset A hA |>.apply_eq_zero_iff x).2 (by simpa using hx)]]
  refine (Finset.sum_congr (g := fun x ↦ if x i₀ = n then (#A : ℝ≥0∞)⁻¹ else 0)
    rfl fun x hx ↦ ?_).trans ?_
  · by_cases hxi : x i₀ = n
    · rw [ite_eq_left hxi, ite_eq_left (by simp [π, hxi]), PMF.uniformFinset_apply_of_mem hA hx]
    · rw [ite_eq_right hxi, ite_eq_right (by simp [π, Ne.symm hxi])]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma uniformFinset_map_coord_toReal {D : ℕ} {A : Finset (Fin D → ℤ)} (hA : A.Nonempty)
    (i₀ : Fin D) (n : ℤ) :
    ((PMF.uniformFinset A hA).map (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀) n).toReal =
      (#(A.filter fun x ↦ x i₀ = n) : ℝ) / (#A : ℝ) := by
  rw [uniformFinset_map_coord_apply hA i₀ n, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma uniformFinset_map_coord_ne_zero_iff {D : ℕ} {A : Finset (Fin D → ℤ)}
    (hA : A.Nonempty) (i₀ : Fin D) (n : ℤ) :
    let π : (Fin D → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀
    (PMF.uniformFinset A hA).map π n ≠ 0 ↔ (A.filter fun x ↦ x i₀ = n).Nonempty := by
  intro π
  rw [uniformFinset_map_coord_apply hA i₀ n, mul_ne_zero_iff, Nat.cast_ne_zero,
    Finset.card_ne_zero, ENNReal.inv_ne_zero]
  exact and_iff_left (ENNReal.natCast_ne_top _)

private lemma uniformFinset_fiberCond_coord {D : ℕ} {A : Finset (Fin D → ℤ)} (hA : A.Nonempty)
    (i₀ : Fin D) (n : ℤ)
    (hn : (PMF.uniformFinset A hA).map (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀) n ≠ 0) :
    let π : (Fin D → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀
    let An := A.filter fun x ↦ x i₀ = n
    have hAn : An.Nonempty := (uniformFinset_map_coord_ne_zero_iff hA i₀ n).mp hn
    (PMF.uniformFinset A hA).fiberCond π n hn = PMF.uniformFinset An hAn := by
  intro π An hAn
  ext x
  rw [PMF.fiberCond_apply, PMF.uniformFinset_apply, uniformFinset_map_coord_apply hA i₀ n]
  by_cases hxAn : x ∈ An
  · have hxA : x ∈ A := (Finset.mem_filter.mp hxAn).1
    have hxi : π x = n := (Finset.mem_filter.mp hxAn).2
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hxi, Set.indicator_of_mem,
      PMF.uniformFinset_apply_of_mem hA hxA, Finset.mem_coe, hxAn]
    have hAn_ne0 : (#An : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hAn.card_pos.ne'
    have hA_ne0 : (#A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
    rw [ENNReal.mul_inv (Or.inl hAn_ne0) (Or.inl (ENNReal.natCast_ne_top _)),
      inv_inv, mul_comm (#An : ℝ≥0∞)⁻¹ (#A : ℝ≥0∞), ← mul_assoc,
      ENNReal.inv_mul_cancel hA_ne0 (ENNReal.natCast_ne_top _), one_mul]
  · simp only [Finset.mem_coe, hxAn, Set.indicator_of_notMem, not_false_eq_true]
    by_cases hxA : x ∈ A
    · have hxi : π x ≠ n := fun h ↦ hxAn (Finset.mem_filter.mpr ⟨hxA, h⟩)
      simp [Set.mem_preimage, Set.mem_singleton_iff, hxi]
    · simp [PMF.uniformFinset_apply_of_notMem hA hxA]

private lemma sum_toReal_pmf_eq_one {p : PMF ℤ} {S : Finset ℤ} (hS : p.support ⊆ (S : Set ℤ)) :
    ∑ x ∈ S, (p x).toReal = 1 := by
  have h1 : ∑ x ∈ S, p x = 1 := by
    rw [← p.tsum_coe]
    exact (tsum_eq_sum fun x hx ↦ (p.apply_eq_zero_iff x).2 fun h ↦ hx (hS h)).symm
  rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x, h1, ENNReal.toReal_one]

private lemma uniformFinset_entropicRuzsaDist_coord_ge_sum {D : ℕ}
    {A B : Finset (Fin D → ℤ)} (hA : A.Nonempty) (hB : B.Nonempty) (i₀ : Fin D) :
    let π : (Fin D → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀
    let X₁ := PMF.uniformFinset A hA
    let X₂ := PMF.uniformFinset B hB
    let Y₁ := X₁.map π
    let Y₂ := X₂.map π
    let S₁ := A.image fun x ↦ x i₀
    let S₂ := B.image fun y ↦ y i₀
    Y₁.support ⊆ (S₁ : Set ℤ) ∧ Y₂.support ⊆ (S₂ : Set ℤ) ∧
      (∀ i ∈ S₁, Y₁ i ≠ 0) ∧ (∀ j ∈ S₂, Y₂ j ≠ 0) ∧
      entropicRuzsaDist Y₁ Y₂ +
        ∑ i ∈ S₁, ∑ j ∈ S₂,
          (if hi : (A.filter fun x ↦ x i₀ = i).Nonempty then
            if hj : (B.filter fun y ↦ y i₀ = j).Nonempty then
              (Y₁ i).toReal * (Y₂ j).toReal * entropicRuzsaDist
                (PMF.uniformFinset (A.filter fun x ↦ x i₀ = i) hi)
                (PMF.uniformFinset (B.filter fun y ↦ y i₀ = j) hj)
            else 0 else 0) ≤ entropicRuzsaDist X₁ X₂ := by
  intro π X₁ X₂ Y₁ Y₂ S₁ S₂
  have hX₁_fin : X₁.support.Finite := PMF.finite_support_uniformFinset A hA
  have hX₂_fin : X₂.support.Finite := PMF.finite_support_uniformFinset B hB
  have hS₁_eq : (hX₁_fin.image π).toFinset = S₁ := by
    ext z; simp [X₁, π, S₁]
  have hS₂_eq : (hX₂_fin.image π).toFinset = S₂ := by
    ext z; simp [X₂, π, S₂]
  have hY₁_supp : Y₁.support ⊆ (S₁ : Set ℤ) := by
    rw [← hS₁_eq]; simp [Y₁, PMF.support_map]
  have hY₂_supp : Y₂.support ⊆ (S₂ : Set ℤ) := by
    rw [← hS₂_eq]; simp [Y₂, PMF.support_map]
  have hY₁_ne0 : ∀ i ∈ S₁, Y₁ i ≠ 0 := fun i hi ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact (uniformFinset_map_coord_ne_zero_iff hA i₀ (x i₀)).mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hY₂_ne0 : ∀ j ∈ S₂, Y₂ j ≠ 0 := fun j hj ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    exact (uniformFinset_map_coord_ne_zero_iff hB i₀ (y i₀)).mpr
      ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
  refine ⟨hY₁_supp, hY₂_supp, hY₁_ne0, hY₂_ne0, ?_⟩
  have hproj := entropicRuzsaDist_addMonoidHom_ge_sum π hX₁_fin hX₂_fin
  rw [hS₁_eq, hS₂_eq] at hproj
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦
    Finset.sum_le_sum fun j hj ↦ ?_)) hproj
  have hy₁ := hY₁_ne0 i hi
  have hy₂ := hY₂_ne0 j hj
  have hAi : (A.filter fun x ↦ x i₀ = i).Nonempty :=
    (uniformFinset_map_coord_ne_zero_iff hA i₀ i).mp hy₁
  have hBj : (B.filter fun y ↦ y i₀ = j).Nonempty :=
    (uniformFinset_map_coord_ne_zero_iff hB i₀ j).mp hy₂
  rw [dite_eq_left hAi, dite_eq_left hBj, dite_eq_left hy₁, dite_eq_left hy₂,
    uniformFinset_fiberCond_coord hA i₀ i hy₁, uniformFinset_fiberCond_coord hB i₀ j hy₂]

private lemma pz_choose_max_fiber {D : ℕ} (S : Finset (ℤ × ℤ)) (proj : ℤ × ℤ → ℤ)
    (F : ℤ × ℤ → Finset (Fin D → ℤ)) (G : ℤ → Finset (Fin D → ℤ)) (M : ℝ) (hM : 0 ≤ M)
    (hsub : ∀ ij ∈ S, F ij ⊆ G (proj ij))
    (hdim : ∀ ij ∈ S, (skewDim (F ij) : ℝ) ≤ M) :
    ∃ F₀ : ℤ → Finset (Fin D → ℤ),
      (∀ m, F₀ m ⊆ G m) ∧ (∀ m, (skewDim (F₀ m) : ℝ) ≤ M) ∧
      (∀ ij ∈ S, #(F ij) ≤ #(F₀ (proj ij))) := by
  classical
  let K_of : ℤ → Finset (ℤ × ℤ) := fun m ↦ S.filter fun ij ↦ proj ij = m
  let F₀ : ℤ → Finset (Fin D → ℤ) := fun m ↦
    if h : (K_of m).Nonempty then
      F (Finset.exists_max_image (K_of m) (fun ij ↦ #(F ij)) h).choose
    else ∅
  refine ⟨F₀, fun m ↦ ?_, fun m ↦ ?_, fun ij hij ↦ ?_⟩
  · dsimp only [F₀]
    split_ifs with h
    · have hmem : (Finset.exists_max_image (K_of m) (fun ij ↦ #(F ij)) h).choose ∈ K_of m :=
        (Finset.exists_max_image (K_of m) (fun ij ↦ #(F ij)) h).choose_spec.1
      rcases Finset.mem_filter.mp hmem with ⟨hijS, hproj⟩
      have hsub' := hsub _ hijS
      rwa [hproj] at hsub'
    · exact Finset.empty_subset _
  · dsimp only [F₀]
    split_ifs with h
    · have hmem : (Finset.exists_max_image (K_of m) (fun ij ↦ #(F ij)) h).choose ∈ K_of m :=
        (Finset.exists_max_image (K_of m) (fun ij ↦ #(F ij)) h).choose_spec.1
      exact hdim _ (Finset.mem_filter.mp hmem).1
    · rw [skewDim_empty, Nat.cast_zero]; exact hM
  · have hijK : ij ∈ K_of (proj ij) := Finset.mem_filter.mpr ⟨hij, rfl⟩
    have hK : (K_of (proj ij)).Nonempty := ⟨ij, hijK⟩
    dsimp only [F₀]
    rw [dite_eq_left hK]
    exact (Finset.exists_max_image (K_of (proj ij)) (fun p ↦ #(F p)) hK).choose_spec.2 ij hijK

private lemma pz_skewDim_biUnion_le {D : ℕ} (i₀ : Fin D) (S₀ : Finset ℤ)
    (F : ℤ → Finset (Fin D → ℤ)) (G : Finset (Fin D → ℤ)) {M : ℝ} (hM : 0 ≤ M)
    (hF_sub : ∀ m, F m ⊆ G.filter (fun x ↦ x i₀ = m))
    (hF_dim : ∀ m, (skewDim (F m) : ℝ) ≤ M) :
    (skewDim (S₀.biUnion F) : ℝ) ≤ M + 1 := by
  let r : ℕ := Nat.floor M
  have hr_le : (r : ℝ) ≤ M := Nat.floor_le hM
  have hle_succ : skewDim (S₀.biUnion F) ≤ r + 1 := by
    rw [skewDim_le_succ_iff]
    refine Or.inr ⟨i₀, fun n ↦ ?_⟩
    by_cases hn : n ∈ S₀
    · have hfil : (S₀.biUnion F).filter (fun x ↦ x i₀ = n) = F n := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨m, _, hxm⟩, hxn⟩
          have hmn : m = n := ((Finset.mem_filter.mp (hF_sub m hxm)).2).symm.trans hxn
          subst hmn; exact hxm
        · intro hxn
          exact ⟨⟨n, hn, hxn⟩, (Finset.mem_filter.mp (hF_sub n hxn)).2⟩
      rw [hfil]
      exact Nat.le_floor (hF_dim n)
    · have hfil : (S₀.biUnion F).filter (fun x ↦ x i₀ = n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hxn
        obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx
        exact hn (hxn ▸ (Finset.mem_filter.mp (hF_sub m hxm)).2 ▸ hm)
      rw [hfil, skewDim_empty]
      exact Nat.zero_le r
  have hcast : (skewDim (S₀.biUnion F) : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hle_succ
  linarith only [hcast, hr_le]

private lemma card_mul_coord_prob_eq {D : ℕ} {A B : Finset (Fin D → ℤ)}
    (hA : A.Nonempty) (hB : B.Nonempty) (i₀ : Fin D) (i j : ℤ) :
    let π := Pi.evalAddMonoidHom (fun _ : Fin D ↦ ℤ) i₀
    (#A : ℝ) * (#B : ℝ) * (((PMF.uniformFinset A hA).map π i).toReal *
        ((PMF.uniformFinset B hB).map π j).toReal) =
      (#(A.filter fun x ↦ x i₀ = i) : ℝ) * (#(B.filter fun x ↦ x i₀ = j) : ℝ) := by
  intro π
  have hA_ne : (#A : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA.card_pos).ne'
  have hB_ne : (#B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB.card_pos).ne'
  dsimp only [π]
  rw [uniformFinset_map_coord_toReal hA i₀ i, uniformFinset_map_coord_toReal hB i₀ j,
    div_eq_mul_inv, div_eq_mul_inv]
  calc (#A : ℝ) * (#B : ℝ) *
        ((#(A.filter fun x ↦ x i₀ = i) : ℝ) * (#A : ℝ)⁻¹ *
          ((#(B.filter fun x ↦ x i₀ = j) : ℝ) * (#B : ℝ)⁻¹))
      = (#(A.filter fun x ↦ x i₀ = i) : ℝ) * (#(B.filter fun x ↦ x i₀ = j) : ℝ) *
          ((#A : ℝ) * (#A : ℝ)⁻¹) * ((#B : ℝ) * (#B : ℝ)⁻¹) := by ring
    _ = (#(A.filter fun x ↦ x i₀ = i) : ℝ) * (#(B.filter fun x ↦ x i₀ = j) : ℝ) := by
        rw [mul_inv_cancel₀ hA_ne, mul_inv_cancel₀ hB_ne, mul_one, mul_one]

private lemma entropy_add_eq_sum_prod {Y₁ Y₂ : PMF ℤ} {S₁ S₂ : Finset ℤ}
    (hY₁_supp : Y₁.support ⊆ (S₁ : Set ℤ)) (hY₂_supp : Y₂.support ⊆ (S₂ : Set ℤ))
    (hY₁_ne0 : ∀ i ∈ S₁, Y₁ i ≠ 0) (hY₂_ne0 : ∀ j ∈ S₂, Y₂ j ≠ 0) :
    pmfEntropy Y₁ + pmfEntropy Y₂ =
      ∑ ij ∈ S₁ ×ˢ S₂, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal *
        (-Real.log ((Y₁ ij.1).toReal * (Y₂ ij.2).toReal)) := by
  have hS₁_sum1 : ∑ i ∈ S₁, (Y₁ i).toReal = 1 := sum_toReal_pmf_eq_one hY₁_supp
  have hS₂_sum1 : ∑ j ∈ S₂, (Y₂ j).toReal = 1 := sum_toReal_pmf_eq_one hY₂_supp
  rw [pmfEntropy_eq_sum_finset hY₁_supp, pmfEntropy_eq_sum_finset hY₂_supp, Finset.sum_product]
  have h1 : ∑ i ∈ S₁, Real.negMulLog (Y₁ i).toReal =
      ∑ i ∈ S₁, ∑ j ∈ S₂, (Y₁ i).toReal * (Y₂ j).toReal * (-Real.log (Y₁ i).toReal) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc Real.negMulLog (Y₁ i).toReal
        = (Y₁ i).toReal * (-Real.log (Y₁ i).toReal) * ∑ j ∈ S₂, (Y₂ j).toReal := by
          rw [hS₂_sum1, Real.negMulLog]; ring
      _ = ∑ j ∈ S₂, (Y₁ i).toReal * (Y₂ j).toReal * (-Real.log (Y₁ i).toReal) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j ∈ S₂, Real.negMulLog (Y₂ j).toReal =
      ∑ i ∈ S₁, ∑ j ∈ S₂, (Y₁ i).toReal * (Y₂ j).toReal * (-Real.log (Y₂ j).toReal) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc Real.negMulLog (Y₂ j).toReal
        = (Y₂ j).toReal * (-Real.log (Y₂ j).toReal) * ∑ i ∈ S₁, (Y₁ i).toReal := by
          rw [hS₁_sum1, Real.negMulLog]; ring
      _ = ∑ i ∈ S₁, (Y₁ i).toReal * (Y₂ j).toReal * (-Real.log (Y₂ j).toReal) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hp1 : 0 < (Y₁ i).toReal := ENNReal.toReal_pos (hY₁_ne0 i hi) (Y₁.apply_ne_top i)
  have hp2 : 0 < (Y₂ j).toReal := ENNReal.toReal_pos (hY₂_ne0 j hj) (Y₂.apply_ne_top j)
  rw [Real.log_mul hp1.ne' hp2.ne']; ring

private lemma pz_case1_step {D : ℕ} {C : ℝ} (hC_pos : 0 < C)
    {A B : Finset (Fin D → ℤ)} (hA : A.Nonempty) (hB : B.Nonempty) (i₀ : Fin D)
    {S₁ S₂ : Finset ℤ}
    (hY₁_supp : ((PMF.uniformFinset A hA).map (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀)).support ⊆
      (S₁ : Set ℤ))
    (hY₂_supp : ((PMF.uniformFinset B hB).map (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀)).support ⊆
      (S₂ : Set ℤ))
    (hY₁_ne0 : ∀ i ∈ S₁,
      (PMF.uniformFinset A hA).map (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀) i ≠ 0)
    (hY₂_ne0 : ∀ j ∈ S₂,
      (PMF.uniformFinset B hB).map (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀) j ≠ 0)
    {k : ℝ} {kFib : ℤ → ℤ → ℝ}
    (hsum_diff :
      let π := Pi.evalAddMonoidHom (fun _ : Fin D ↦ ℤ) i₀
      let Y₁ := (PMF.uniformFinset A hA).map π
      let Y₂ := (PMF.uniformFinset B hB).map π
      entropicRuzsaDist Y₁ Y₂ ≤
        ∑ ij ∈ S₁ ×ˢ S₂, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal * (k - kFib ij.1 ij.2))
    (hH_le_C :
      let π := Pi.evalAddMonoidHom (fun _ : Fin D ↦ ℤ) i₀
      let Y₁ := (PMF.uniformFinset A hA).map π
      let Y₂ := (PMF.uniformFinset B hB).map π
      pmfEntropy Y₁ + pmfEntropy Y₂ ≤ C * entropicRuzsaDist Y₁ Y₂)
    (hIH : ∀ i ∈ S₁, ∀ j ∈ S₂,
      ∃ A' ⊆ A.filter (fun x ↦ x i₀ = i), ∃ B' ⊆ B.filter (fun x ↦ x i₀ = j),
        A'.Nonempty ∧ B'.Nonempty ∧
        Real.exp (-C * kFib i j) * (#(A.filter fun x ↦ x i₀ = i) : ℝ) *
          (#(B.filter fun x ↦ x i₀ = j) : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) ∧
        (skewDim A' : ℝ) ≤ C * kFib i j ∧ (skewDim B' : ℝ) ≤ C * kFib i j) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
      Real.exp (-C * k) * (#A : ℝ) * (#B : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) ∧
      (skewDim A' : ℝ) ≤ C * k ∧ (skewDim B' : ℝ) ≤ C * k := by
  let π := Pi.evalAddMonoidHom (fun _ : Fin D ↦ ℤ) i₀
  let Y₁ := (PMF.uniformFinset A hA).map π
  let Y₂ := (PMF.uniformFinset B hB).map π
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨y, hy⟩ := Y₁.support_nonempty; exact ⟨y, Finset.mem_coe.mp (hY₁_supp hy)⟩
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨y, hy⟩ := Y₂.support_nonempty; exact ⟨y, Finset.mem_coe.mp (hY₂_supp hy)⟩
  have hHY_sum := entropy_add_eq_sum_prod hY₁_supp hY₂_supp hY₁_ne0 hY₂_ne0
  have havg_le : ∑ ij ∈ S₁ ×ˢ S₂, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal *
      (kFib ij.1 ij.2 - (1 / C) * Real.log ((Y₁ ij.1).toReal * (Y₂ ij.2).toReal) - k) ≤ 0 := by
    have hC_sum : (pmfEntropy Y₁ + pmfEntropy Y₂) / C ≤ entropicRuzsaDist Y₁ Y₂ :=
      (div_le_iff₀ hC_pos).mpr (by linarith only [hH_le_C])
    have hexp : ∑ ij ∈ S₁ ×ˢ S₂, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal *
        (kFib ij.1 ij.2 - (1 / C) * Real.log ((Y₁ ij.1).toReal * (Y₂ ij.2).toReal) - k) =
        (pmfEntropy Y₁ + pmfEntropy Y₂) / C -
          ∑ ij ∈ S₁ ×ˢ S₂, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal * (k - kFib ij.1 ij.2) := by
      rw [hHY_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [one_div, div_eq_mul_inv]; ring
    linarith only [hC_sum, hsum_diff, hexp]
  have hex_pair : ∃ ij ∈ S₁ ×ˢ S₂,
      kFib ij.1 ij.2 - (1 / C) * Real.log ((Y₁ ij.1).toReal * (Y₂ ij.2).toReal) ≤ k := by
    by_contra hnone
    push Not at hnone
    have hpos_sum : 0 < ∑ ij ∈ S₁ ×ˢ S₂, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal *
        (kFib ij.1 ij.2 - (1 / C) * Real.log ((Y₁ ij.1).toReal * (Y₂ ij.2).toReal) - k) := by
      refine Finset.sum_pos ?_ (hS₁_ne.product hS₂_ne)
      intro ij hij
      rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
      have hp1 : 0 < (Y₁ ij.1).toReal := ENNReal.toReal_pos (hY₁_ne0 ij.1 hi) (Y₁.apply_ne_top ij.1)
      have hp2 : 0 < (Y₂ ij.2).toReal := ENNReal.toReal_pos (hY₂_ne0 ij.2 hj) (Y₂.apply_ne_top ij.2)
      exact mul_pos (mul_pos hp1 hp2) (sub_pos.mpr (hnone ij hij))
    linarith only [havg_le, hpos_sum]
  obtain ⟨⟨i, j⟩, hij, hij_le⟩ := hex_pair
  rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
  have hp1_pos : 0 < (Y₁ i).toReal := ENNReal.toReal_pos (hY₁_ne0 i hi) (Y₁.apply_ne_top i)
  have hp2_pos : 0 < (Y₂ j).toReal := ENNReal.toReal_pos (hY₂_ne0 j hj) (Y₂.apply_ne_top j)
  have hp1_le1 : (Y₁ i).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (Y₁.coe_le_one i)
  have hp2_le1 : (Y₂ j).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (Y₂.coe_le_one j)
  have hprod_le1 : (Y₁ i).toReal * (Y₂ j).toReal ≤ 1 :=
    (mul_le_mul_of_nonneg_right hp1_le1 hp2_pos.le).trans (by linarith only [hp2_le1])
  have hlog_np : Real.log ((Y₁ i).toReal * (Y₂ j).toReal) ≤ 0 :=
    Real.log_nonpos (mul_pos hp1_pos hp2_pos).le hprod_le1
  have hkij_le_k : kFib i j ≤ k := by
    have h1 : 0 ≤ -(1 / C) * Real.log ((Y₁ i).toReal * (Y₂ j).toReal) :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr hC_pos.le)) hlog_np
    linarith only [hij_le, h1]
  obtain ⟨A', hA'sub, B', hB'sub, hA'ne, hB'ne, hcard_ij, hdimA_ij, hdimB_ij⟩ := hIH i hi j hj
  refine ⟨A', hA'sub.trans (Finset.filter_subset _ _), B', hB'sub.trans (Finset.filter_subset _ _),
    hA'ne, hB'ne, ?_, ?_, ?_⟩
  · have hexp_mul : Real.exp (-C * k) ≤
        Real.exp (-C * kFib i j) * ((Y₁ i).toReal * (Y₂ j).toReal) := by
      have hle_log : -C * k ≤ -C * kFib i j + Real.log ((Y₁ i).toReal * (Y₂ j).toReal) := by
        have hmul := mul_le_mul_of_nonneg_left hij_le hC_pos.le
        have hdiv : C * (1 / C) = 1 := mul_one_div_cancel hC_pos.ne'
        have heq : C * (kFib i j - (1 / C) * Real.log ((Y₁ i).toReal * (Y₂ j).toReal)) =
            C * kFib i j - Real.log ((Y₁ i).toReal * (Y₂ j).toReal) := by
          rw [mul_sub, ← mul_assoc, hdiv, one_mul]
        linarith only [hmul, heq]
      calc Real.exp (-C * k)
          ≤ Real.exp (-C * kFib i j + Real.log ((Y₁ i).toReal * (Y₂ j).toReal)) :=
            Real.exp_le_exp.mpr hle_log
        _ = Real.exp (-C * kFib i j) * ((Y₁ i).toReal * (Y₂ j).toReal) := by
            rw [Real.exp_add, Real.exp_log (mul_pos hp1_pos hp2_pos)]
    have hmul_AB := mul_le_mul_of_nonneg_right hexp_mul
      (by positivity : (0 : ℝ) ≤ (#A : ℝ) * (#B : ℝ))
    have hprod_eq := card_mul_coord_prob_eq hA hB i₀ i j
    calc Real.exp (-C * k) * (#A : ℝ) * (#B : ℝ)
        = Real.exp (-C * k) * ((#A : ℝ) * (#B : ℝ)) := by ring
      _ ≤ Real.exp (-C * kFib i j) * ((Y₁ i).toReal * (Y₂ j).toReal) * ((#A : ℝ) * (#B : ℝ)) :=
          hmul_AB
      _ = Real.exp (-C * kFib i j) * ((#A : ℝ) * (#B : ℝ) * ((Y₁ i).toReal * (Y₂ j).toReal)) := by
          ring
      _ = Real.exp (-C * kFib i j) *
            (#(A.filter fun x ↦ x i₀ = i) : ℝ) * (#(B.filter fun x ↦ x i₀ = j) : ℝ) := by
          rw [hprod_eq]; ring
      _ ≤ (#A' : ℝ) * (#B' : ℝ) := hcard_ij
  · exact hdimA_ij.trans (mul_le_mul_of_nonneg_left hkij_le_k hC_pos.le)
  · exact hdimB_ij.trans (mul_le_mul_of_nonneg_left hkij_le_k hC_pos.le)

private lemma pz_case2_step {D : ℕ} {C ε : ℝ} (hC_pos : 0 < C) (hε_pos : 0 < ε)
    (hCε : C * (ε / 2) = 1)
    {A B : Finset (Fin D → ℤ)} (hA : A.Nonempty) (hB : B.Nonempty) (i₀ : Fin D)
    {S₁ S₂ : Finset ℤ}
    (hY₁_supp : ((PMF.uniformFinset A hA).map (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀)).support ⊆
      (S₁ : Set ℤ))
    (hY₂_supp : ((PMF.uniformFinset B hB).map (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀)).support ⊆
      (S₂ : Set ℤ))
    {k : ℝ} {kFib : ℤ → ℤ → ℝ}
    (hsum_diff :
      let π := Pi.evalAddMonoidHom (fun _ : Fin D ↦ ℤ) i₀
      let Y₁ := (PMF.uniformFinset A hA).map π
      let Y₂ := (PMF.uniformFinset B hB).map π
      entropicRuzsaDist Y₁ Y₂ ≤
        ∑ ij ∈ S₁ ×ˢ S₂, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal * (k - kFib ij.1 ij.2))
    (hY_le_k :
      entropicRuzsaDist ((PMF.uniformFinset A hA).map (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀))
        ((PMF.uniformFinset B hB).map (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀)) ≤ k)
    (hcase2 :
      ε < entropicRuzsaDist ((PMF.uniformFinset A hA).map (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀))
        ((PMF.uniformFinset B hB).map (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀)))
    (hIH : ∀ i ∈ S₁, ∀ j ∈ S₂, ε / 2 < k - kFib i j →
      ∃ A' ⊆ A.filter (fun x ↦ x i₀ = i), ∃ B' ⊆ B.filter (fun x ↦ x i₀ = j),
        A'.Nonempty ∧ B'.Nonempty ∧
        Real.exp (-C * kFib i j) * (#(A.filter fun x ↦ x i₀ = i) : ℝ) *
          (#(B.filter fun x ↦ x i₀ = j) : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) ∧
        (skewDim A' : ℝ) ≤ C * kFib i j ∧ (skewDim B' : ℝ) ≤ C * kFib i j) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
      Real.exp (-C * k) * (#A : ℝ) * (#B : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) ∧
      (skewDim A' : ℝ) ≤ C * k ∧ (skewDim B' : ℝ) ≤ C * k := by
  classical
  let π := Pi.evalAddMonoidHom (fun _ : Fin D ↦ ℤ) i₀
  let Y₁ := (PMF.uniformFinset A hA).map π
  let Y₂ := (PMF.uniformFinset B hB).map π
  have hS₁_sum1 : ∑ i ∈ S₁, (Y₁ i).toReal = 1 := sum_toReal_pmf_eq_one hY₁_supp
  have hS₂_sum1 : ∑ j ∈ S₂, (Y₂ j).toReal = 1 := sum_toReal_pmf_eq_one hY₂_supp
  let S := (S₁ ×ˢ S₂).filter fun ij ↦ ε / 2 < k - kFib ij.1 ij.2
  have hcompl_le : ∑ ij ∈ (S₁ ×ˢ S₂) \ S,
      (Y₁ ij.1).toReal * (Y₂ ij.2).toReal * (k - kFib ij.1 ij.2) ≤ ε / 2 := by
    have h1 : ∑ ij ∈ (S₁ ×ˢ S₂) \ S,
        (Y₁ ij.1).toReal * (Y₂ ij.2).toReal * (k - kFib ij.1 ij.2) ≤
        ∑ ij ∈ (S₁ ×ˢ S₂) \ S, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal * (ε / 2) := by
      refine Finset.sum_le_sum fun ij hij ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hij
      exact mul_le_mul_of_nonneg_left (le_of_not_gt (hij.2 hij.1))
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have h2 : ∑ ij ∈ (S₁ ×ˢ S₂) \ S, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal ≤ 1 := by
      calc ∑ ij ∈ (S₁ ×ˢ S₂) \ S, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal
          ≤ ∑ ij ∈ S₁ ×ˢ S₂, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦
              mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        _ = 1 := by
            rw [Finset.sum_product]
            calc ∑ i ∈ S₁, ∑ j ∈ S₂, (Y₁ i).toReal * (Y₂ j).toReal
                = ∑ i ∈ S₁, (Y₁ i).toReal * ∑ j ∈ S₂, (Y₂ j).toReal :=
                  Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
              _ = 1 := by simp_rw [hS₂_sum1, mul_one]; exact hS₁_sum1
    calc ∑ ij ∈ (S₁ ×ˢ S₂) \ S,
          (Y₁ ij.1).toReal * (Y₂ ij.2).toReal * (k - kFib ij.1 ij.2)
        ≤ (∑ ij ∈ (S₁ ×ˢ S₂) \ S, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal) * (ε / 2) := by
          rwa [Finset.sum_mul]
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right h2 (by linarith only [hε_pos])
      _ = ε / 2 := one_mul _
  have hS_ge : ε / 2 ≤
      ∑ ij ∈ S, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal * (k - kFib ij.1 ij.2) := by
    have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := S₁ ×ˢ S₂)
      (f := fun ij ↦ (Y₁ ij.1).toReal * (Y₂ ij.2).toReal * (k - kFib ij.1 ij.2))
      (Finset.filter_subset _ _)
    linarith only [hcase2, hsum_diff, hcompl_le, hsplit]
  have hIH_S : ∀ ij : ℤ × ℤ, ∃ A' B' : Finset (Fin D → ℤ), ij ∈ S →
      A' ⊆ A.filter (fun x ↦ x i₀ = ij.1) ∧ B' ⊆ B.filter (fun x ↦ x i₀ = ij.2) ∧
      Real.exp (-C * kFib ij.1 ij.2) * (#(A.filter fun x ↦ x i₀ = ij.1) : ℝ) *
        (#(B.filter fun x ↦ x i₀ = ij.2) : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) ∧
      (skewDim A' : ℝ) ≤ C * kFib ij.1 ij.2 ∧ (skewDim B' : ℝ) ≤ C * kFib ij.1 ij.2 := by
    intro ij
    by_cases hij : ij ∈ S
    · have hij' := Finset.mem_filter.mp hij
      rcases Finset.mem_product.mp hij'.1 with ⟨hi, hj⟩
      obtain ⟨A', hA's, B', hB's, _, _, hcd, hdA, hdB⟩ := hIH ij.1 hi ij.2 hj hij'.2
      exact ⟨A', B', fun _ ↦ ⟨hA's, hB's, hcd, hdA, hdB⟩⟩
    · exact ⟨∅, ∅, fun h ↦ (hij h).elim⟩
  choose A_ij B_ij hSpec using hIH_S
  have hCk_ge2 : 2 ≤ C * k := by
    have h1 : C * ε ≤ C * k := mul_le_mul_of_nonneg_left (hcase2.le.trans hY_le_k) hC_pos.le
    have h2 : C * ε = 2 := by linarith only [hCε]
    linarith only [h1, h2]
  have hdim_bd : ∀ ij ∈ S, C * kFib ij.1 ij.2 ≤ C * k - 1 := fun ij hij ↦ by
    have hle : kFib ij.1 ij.2 ≤ k - ε / 2 := by linarith only [(Finset.mem_filter.mp hij).2]
    calc C * kFib ij.1 ij.2 ≤ C * (k - ε / 2) := mul_le_mul_of_nonneg_left hle hC_pos.le
      _ = C * k - 1 := by rw [mul_sub, hCε]
  obtain ⟨A_i, hA_i_sub, hA_i_dim, hA_ij_le⟩ :=
    pz_choose_max_fiber S Prod.fst A_ij (fun i ↦ A.filter fun x ↦ x i₀ = i) (C * k - 1)
      (by linarith only [hCk_ge2]) (fun ij hij ↦ (hSpec ij hij).1)
      (fun ij hij ↦ (hSpec ij hij).2.2.2.1.trans (hdim_bd ij hij))
  obtain ⟨B_j, hB_j_sub, hB_j_dim, hB_ij_le⟩ :=
    pz_choose_max_fiber S Prod.snd B_ij (fun j ↦ B.filter fun x ↦ x i₀ = j) (C * k - 1)
      (by linarith only [hCk_ge2]) (fun ij hij ↦ (hSpec ij hij).2.1)
      (fun ij hij ↦ (hSpec ij hij).2.2.2.2.trans (hdim_bd ij hij))
  let A' := S₁.biUnion A_i
  let B' := S₂.biUnion B_j
  have hA'_sub : A' ⊆ A :=
    Finset.biUnion_subset.mpr fun i _ ↦ (hA_i_sub i).trans (Finset.filter_subset _ _)
  have hB'_sub : B' ⊆ B :=
    Finset.biUnion_subset.mpr fun j _ ↦ (hB_j_sub j).trans (Finset.filter_subset _ _)
  have hA'_card : #A' = ∑ i ∈ S₁, #(A_i i) := Finset.card_biUnion fun i₁ _ i₂ _ h12 ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ h12
      ((Finset.mem_filter.mp (hA_i_sub i₁ hx₁)).2.symm.trans
        (Finset.mem_filter.mp (hA_i_sub i₂ hx₂)).2)
  have hB'_card : #B' = ∑ j ∈ S₂, #(B_j j) := Finset.card_biUnion fun j₁ _ j₂ _ h12 ↦
    Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ h12
      ((Finset.mem_filter.mp (hB_j_sub j₁ hy₁)).2.symm.trans
        (Finset.mem_filter.mp (hB_j_sub j₂ hy₂)).2)
  have hcard_bound : Real.exp (-C * k) * (#A : ℝ) * (#B : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) := by
    have hmul_S : Real.exp (-C * k) * (#A : ℝ) * (#B : ℝ) ≤
        (#A : ℝ) * (#B : ℝ) * ∑ ij ∈ S,
          (Real.exp (-C * k) * (C * (k - kFib ij.1 ij.2))) *
            ((Y₁ ij.1).toReal * (Y₂ ij.2).toReal) := by
      have hC_sum : 1 ≤
          C * ∑ ij ∈ S, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal * (k - kFib ij.1 ij.2) := by
        rw [← hCε]; exact mul_le_mul_of_nonneg_left hS_ge hC_pos.le
      have hstep := mul_le_mul_of_nonneg_left hC_sum
        (mul_nonneg (Real.exp_pos (-C * k)).le (by positivity : (0 : ℝ) ≤ (#A : ℝ) * (#B : ℝ)))
      rw [mul_one] at hstep
      calc Real.exp (-C * k) * (#A : ℝ) * (#B : ℝ)
          = Real.exp (-C * k) * ((#A : ℝ) * (#B : ℝ)) := by ring
        _ ≤ Real.exp (-C * k) * ((#A : ℝ) * (#B : ℝ)) *
              (C * ∑ ij ∈ S, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal * (k - kFib ij.1 ij.2)) := hstep
        _ = (#A : ℝ) * (#B : ℝ) * ∑ ij ∈ S,
              (Real.exp (-C * k) * (C * (k - kFib ij.1 ij.2))) *
                ((Y₁ ij.1).toReal * (Y₂ ij.2).toReal) := by
            rw [Finset.mul_sum (s := S), Finset.mul_sum (s := S), Finset.mul_sum (s := S)]
            refine Finset.sum_congr rfl fun ij _ ↦ ?_; ring
    calc Real.exp (-C * k) * (#A : ℝ) * (#B : ℝ)
        ≤ (#A : ℝ) * (#B : ℝ) * ∑ ij ∈ S,
            (Real.exp (-C * k) * (C * (k - kFib ij.1 ij.2))) *
              ((Y₁ ij.1).toReal * (Y₂ ij.2).toReal) := hmul_S
      _ ≤ (#A : ℝ) * (#B : ℝ) * ∑ ij ∈ S,
            Real.exp (-C * kFib ij.1 ij.2) * ((Y₁ ij.1).toReal * (Y₂ ij.2).toReal) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ij _ ↦ ?_) (by positivity)
          have hexp_ineq : C * (k - kFib ij.1 ij.2) ≤ Real.exp (C * (k - kFib ij.1 ij.2)) := by
            linarith only [Real.add_one_le_exp (C * (k - kFib ij.1 ij.2))]
          have hmul : Real.exp (-C * k) * (C * (k - kFib ij.1 ij.2)) ≤
              Real.exp (-C * kFib ij.1 ij.2) := by
            calc Real.exp (-C * k) * (C * (k - kFib ij.1 ij.2))
                ≤ Real.exp (-C * k) * Real.exp (C * (k - kFib ij.1 ij.2)) :=
                  mul_le_mul_of_nonneg_left hexp_ineq (Real.exp_pos _).le
              _ = Real.exp (-C * kFib ij.1 ij.2) := by
                  rw [← Real.exp_add]; congr 1; ring
          exact mul_le_mul_of_nonneg_right hmul
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      _ = ∑ ij ∈ S, Real.exp (-C * kFib ij.1 ij.2) *
            (#(A.filter fun x ↦ x i₀ = ij.1) : ℝ) * (#(B.filter fun x ↦ x i₀ = ij.2) : ℝ) := by
          rw [Finset.mul_sum (s := S)]
          refine Finset.sum_congr rfl fun ij _ ↦ ?_
          calc (#A : ℝ) * (#B : ℝ) *
                (Real.exp (-C * kFib ij.1 ij.2) * ((Y₁ ij.1).toReal * (Y₂ ij.2).toReal))
              = Real.exp (-C * kFib ij.1 ij.2) *
                  ((#A : ℝ) * (#B : ℝ) * ((Y₁ ij.1).toReal * (Y₂ ij.2).toReal)) := by ring
            _ = Real.exp (-C * kFib ij.1 ij.2) * (#(A.filter fun x ↦ x i₀ = ij.1) : ℝ) *
                  (#(B.filter fun x ↦ x i₀ = ij.2) : ℝ) := by
                rw [card_mul_coord_prob_eq hA hB i₀ ij.1 ij.2]; ring
      _ ≤ ∑ ij ∈ S, (#(A_ij ij) : ℝ) * (#(B_ij ij) : ℝ) :=
          Finset.sum_le_sum fun ij hij ↦ (hSpec ij hij).2.2.1
      _ ≤ ∑ ij ∈ S, (#(A_i ij.1) : ℝ) * (#(B_j ij.2) : ℝ) :=
          Finset.sum_le_sum fun ij hij ↦ mul_le_mul
            (Nat.cast_le.mpr (hA_ij_le ij hij)) (Nat.cast_le.mpr (hB_ij_le ij hij))
            (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ ∑ ij ∈ S₁ ×ˢ S₂, (#(A_i ij.1) : ℝ) * (#(B_j ij.2) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (#A' : ℝ) * (#B' : ℝ) := by
          rw [hA'_card, hB'_card, Nat.cast_sum, Nat.cast_sum, Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only
          exact (Finset.mul_sum S₂ (fun j ↦ (#(B_j j) : ℝ)) (#(A_i i) : ℝ)).symm
  have hAB'_pos : 0 < (#A' : ℝ) * (#B' : ℝ) := lt_of_lt_of_le (by positivity) hcard_bound
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_left hAB'_pos
    (Nat.cast_nonneg _)))
  have hB'_ne : B'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right hAB'_pos
    (Nat.cast_nonneg _)))
  have hskewA' : (skewDim A' : ℝ) ≤ C * k := by
    have h := pz_skewDim_biUnion_le i₀ S₁ A_i A (by linarith only [hCk_ge2]) hA_i_sub hA_i_dim
    linarith only [h]
  have hskewB' : (skewDim B' : ℝ) ≤ C * k := by
    have h := pz_skewDim_biUnion_le i₀ S₂ B_j B (by linarith only [hCk_ge2]) hB_j_sub hB_j_dim
    linarith only [h]
  exact ⟨A', hA'_sub, B', hB'_sub, hA'_ne, hB'_ne, hcard_bound, hskewA', hskewB'⟩

private lemma coord_nontrivial_of_card_gt_one {D : ℕ} {A B : Finset (Fin D → ℤ)}
    (h : ¬ (A.card ≤ 1 ∧ B.card ≤ 1)) :
    ∃ i₀ : Fin D, 1 < (A.image fun x ↦ x i₀).card ∨ 1 < (B.image fun y ↦ y i₀).card := by
  rw [not_and_or, not_le, not_le] at h
  rcases h with hA2 | hB2
  · obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp hA2
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin D, a₁ i₀ ≠ a₂ i₀ := by
      by_contra hforall; push Not at hforall; exact ha12 (funext hforall)
    exact ⟨i₀, Or.inl (Finset.one_lt_card.mpr ⟨_, Finset.mem_image_of_mem _ ha₁,
      _, Finset.mem_image_of_mem _ ha₂, hi₀⟩)⟩
  · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp hB2
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin D, b₁ i₀ ≠ b₂ i₀ := by
      by_contra hforall; push Not at hforall; exact hb12 (funext hforall)
    exact ⟨i₀, Or.inr (Finset.one_lt_card.mpr ⟨_, Finset.mem_image_of_mem _ hb₁,
      _, Finset.mem_image_of_mem _ hb₂, hi₀⟩)⟩

private lemma card_filter_lt_of_one_lt_card_image {D : ℕ} (A : Finset (Fin D → ℤ))
    (i₀ : Fin D) (himg : 1 < (A.image fun x ↦ x i₀).card) (i : ℤ) :
    #(A.filter fun x ↦ x i₀ = i) < #A := by
  obtain ⟨m₁, hm₁, m₂, hm₂, hm12⟩ := Finset.one_lt_card.mp himg
  have hne : ∃ x ∈ A, x i₀ ≠ i := by
    by_cases hm : m₁ = i
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm₂; exact ⟨x, hx, fun h ↦ hm12 (hm.trans h.symm)⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm₁; exact ⟨x, hx, hm⟩
  obtain ⟨x, hxA, hxi⟩ := hne
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
    fun heq ↦ hxi (Finset.mem_filter.mp (heq.symm ▸ hxA : x ∈ A.filter fun x ↦ x i₀ = i)).2⟩)

private lemma filter_coord_card_mul_lt {D : ℕ} {A B : Finset (Fin D → ℤ)}
    (hA : A.Nonempty) (hB : B.Nonempty) (i₀ : Fin D)
    (hi₀ : 1 < (A.image fun x ↦ x i₀).card ∨ 1 < (B.image fun y ↦ y i₀).card)
    {i j : ℤ} (_ : i ∈ A.image fun x ↦ x i₀) (_ : j ∈ B.image fun y ↦ y i₀) :
    #(A.filter fun x ↦ x i₀ = i) * #(B.filter fun y ↦ y i₀ = j) < #A * #B := by
  have hAi_le := Finset.card_le_card (Finset.filter_subset (fun x ↦ x i₀ = i) A)
  have hBj_le := Finset.card_le_card (Finset.filter_subset (fun y ↦ y i₀ = j) B)
  rcases hi₀ with hAimg | hBimg
  · exact Nat.mul_lt_mul_of_lt_of_le (card_filter_lt_of_one_lt_card_image A i₀ hAimg i)
      hBj_le hB.card_pos
  · exact Nat.mul_lt_mul_of_le_of_lt hAi_le
      (card_filter_lt_of_one_lt_card_image B i₀ hBimg j) hA.card_pos

private lemma exists_subsets_card_and_skewDim_le_of_small_entropy_bound
    (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hprop13 : ∀ {Y₁ Y₂ : PMF ℤ}, Y₁.support.Finite → Y₂.support.Finite →
      entropicRuzsaDist Y₁ Y₂ ≤ ε₀ →
      pmfEntropy Y₁ + pmfEntropy Y₂ ≤ 48 * entropicRuzsaDist Y₁ Y₂) :
    let ε := min ε₀ (1 / 24)
    let C := 2 / ε
    0 < C ∧ ∀ (D : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty),
      ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
        Real.exp (-C * entropicRuzsaDist (PMF.uniformFinset A hA)
          (PMF.uniformFinset B hB)) * (#A : ℝ) * (#B : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) ∧
        (skewDim A' : ℝ) ≤ C * entropicRuzsaDist (PMF.uniformFinset A hA)
          (PMF.uniformFinset B hB) ∧
        (skewDim B' : ℝ) ≤ C * entropicRuzsaDist (PMF.uniformFinset A hA)
          (PMF.uniformFinset B hB) := by
  intro ε C
  have hε_pos : 0 < ε := lt_min hε₀ (by norm_num)
  have hC_pos : 0 < C := div_pos (by norm_num) hε_pos
  have h48_le_C : 48 ≤ C := (le_div_iff₀ hε_pos).mpr (by linarith only [min_le_right ε₀ (1 / 24)])
  have hCε : C * (ε / 2) = 1 := by dsimp [C]; field_simp [hε_pos.ne']
  refine ⟨hC_pos, fun D A B hA hB ↦ ?_⟩
  suffices hrec : ∀ (N : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty),
      #A * #B ≤ N →
      ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
        Real.exp (-C * entropicRuzsaDist (PMF.uniformFinset A hA)
          (PMF.uniformFinset B hB)) * (#A : ℝ) * (#B : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) ∧
        (skewDim A' : ℝ) ≤ C * entropicRuzsaDist (PMF.uniformFinset A hA)
          (PMF.uniformFinset B hB) ∧
        (skewDim B' : ℝ) ≤ C * entropicRuzsaDist (PMF.uniformFinset A hA)
          (PMF.uniformFinset B hB) from
    hrec (#A * #B) A B hA hB le_rfl
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro A B hA hB hN
    let X₁ := PMF.uniformFinset A hA
    let X₂ := PMF.uniformFinset B hB
    have hX₁_fin : X₁.support.Finite := PMF.finite_support_uniformFinset A hA
    have hX₂_fin : X₂.support.Finite := PMF.finite_support_uniformFinset B hB
    let k := entropicRuzsaDist X₁ X₂
    have hk_nn : 0 ≤ k := entropicRuzsaDist_nonneg hX₁_fin hX₂_fin
    by_cases hbase : A.card ≤ 1 ∧ B.card ≤ 1
    · refine ⟨A, Finset.Subset.rfl, B, Finset.Subset.rfl, hA, hB, ?_, ?_, ?_⟩
      · have hexp_le : Real.exp (-C * k) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC_pos.le) hk_nn)
        have := mul_le_mul_of_nonneg_right hexp_le (by positivity : (0 : ℝ) ≤ (#A : ℝ) * (#B : ℝ))
        linarith only [this]
      · rw [skewDim_eq_zero_iff.mpr hbase.1, Nat.cast_zero]; exact mul_nonneg hC_pos.le hk_nn
      · rw [skewDim_eq_zero_iff.mpr hbase.2, Nat.cast_zero]; exact mul_nonneg hC_pos.le hk_nn
    · obtain ⟨i₀, hi₀⟩ := coord_nontrivial_of_card_gt_one hbase
      let π : (Fin D → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ ↦ ℤ) i₀
      let Y₁ := X₁.map π
      let Y₂ := X₂.map π
      let S₁ := A.image fun x ↦ x i₀
      let S₂ := B.image fun y ↦ y i₀
      obtain ⟨hY₁_supp, hY₂_supp, hY₁_ne0, hY₂_ne0, hproj⟩ :=
        uniformFinset_entropicRuzsaDist_coord_ge_sum hA hB i₀
      have hY₁_fin : Y₁.support.Finite := S₁.finite_toSet.subset hY₁_supp
      have hY₂_fin : Y₂.support.Finite := S₂.finite_toSet.subset hY₂_supp
      have hS₁_sum1 : ∑ i ∈ S₁, (Y₁ i).toReal = 1 := sum_toReal_pmf_eq_one hY₁_supp
      have hS₂_sum1 : ∑ j ∈ S₂, (Y₂ j).toReal = 1 := sum_toReal_pmf_eq_one hY₂_supp
      let kFib : ℤ → ℤ → ℝ := fun i j ↦
        if hi : (A.filter fun x ↦ x i₀ = i).Nonempty then
          if hj : (B.filter fun y ↦ y i₀ = j).Nonempty then
            entropicRuzsaDist
              (PMF.uniformFinset (A.filter fun x ↦ x i₀ = i) hi)
              (PMF.uniformFinset (B.filter fun y ↦ y i₀ = j) hj)
          else 0
        else 0
      have hsum_diff : entropicRuzsaDist Y₁ Y₂ ≤
          ∑ ij ∈ S₁ ×ˢ S₂, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal * (k - kFib ij.1 ij.2) := by
        have hsum1 : ∑ i ∈ S₁, ∑ j ∈ S₂, (Y₁ i).toReal * (Y₂ j).toReal = 1 := by
          calc ∑ i ∈ S₁, ∑ j ∈ S₂, (Y₁ i).toReal * (Y₂ j).toReal
              = ∑ i ∈ S₁, (Y₁ i).toReal * ∑ j ∈ S₂, (Y₂ j).toReal :=
                Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
            _ = 1 := by simp_rw [hS₂_sum1, mul_one]; exact hS₁_sum1
        have hproj' : entropicRuzsaDist Y₁ Y₂ +
            ∑ i ∈ S₁, ∑ j ∈ S₂, (Y₁ i).toReal * (Y₂ j).toReal * kFib i j ≤ k := by
          refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦
            Finset.sum_le_sum fun j hj ↦ ?_)) hproj
          obtain ⟨a, ha⟩ := Finset.mem_image.mp hi
          obtain ⟨b, hb⟩ := Finset.mem_image.mp hj
          have hAi : (A.filter fun x ↦ x i₀ = i).Nonempty := ⟨a, Finset.mem_filter.mpr ha⟩
          have hBj : (B.filter fun y ↦ y i₀ = j).Nonempty := ⟨b, Finset.mem_filter.mpr hb⟩
          dsimp only [kFib]
          rw [dite_eq_left hAi, dite_eq_left hBj, dite_eq_left hAi, dite_eq_left hBj]
        have hsplit : ∑ ij ∈ S₁ ×ˢ S₂, (Y₁ ij.1).toReal * (Y₂ ij.2).toReal * (k - kFib ij.1 ij.2) =
            k - ∑ i ∈ S₁, ∑ j ∈ S₂, (Y₁ i).toReal * (Y₂ j).toReal * kFib i j := by
          rw [Finset.sum_product]
          simp only [mul_sub, Finset.sum_sub_distrib]
          have hk_sum : ∑ i ∈ S₁, ∑ j ∈ S₂, (Y₁ i).toReal * (Y₂ j).toReal * k = k := by
            calc ∑ i ∈ S₁, ∑ j ∈ S₂, (Y₁ i).toReal * (Y₂ j).toReal * k
                = ∑ i ∈ S₁, (∑ j ∈ S₂, (Y₁ i).toReal * (Y₂ j).toReal) * k :=
                  Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul ..).symm
              _ = (∑ i ∈ S₁, ∑ j ∈ S₂, (Y₁ i).toReal * (Y₂ j).toReal) * k :=
                  (Finset.sum_mul ..).symm
              _ = k := by rw [hsum1, one_mul]
          rw [hk_sum]
        linarith only [hproj', hsplit]
      have hIH_rec : ∀ i ∈ S₁, ∀ j ∈ S₂,
          ∃ A' ⊆ A.filter (fun x ↦ x i₀ = i), ∃ B' ⊆ B.filter (fun x ↦ x i₀ = j),
            A'.Nonempty ∧ B'.Nonempty ∧
            Real.exp (-C * kFib i j) * (#(A.filter fun x ↦ x i₀ = i) : ℝ) *
              (#(B.filter fun y ↦ y i₀ = j) : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) ∧
            (skewDim A' : ℝ) ≤ C * kFib i j ∧ (skewDim B' : ℝ) ≤ C * kFib i j := by
        intro i hi j hj
        obtain ⟨a, ha⟩ := Finset.mem_image.mp hi
        obtain ⟨b, hb⟩ := Finset.mem_image.mp hj
        have hAi : (A.filter fun x ↦ x i₀ = i).Nonempty := ⟨a, Finset.mem_filter.mpr ha⟩
        have hBj : (B.filter fun y ↦ y i₀ = j).Nonempty := ⟨b, Finset.mem_filter.mpr hb⟩
        have hlt := (filter_coord_card_mul_lt hA hB i₀ hi₀ hi hj).trans_le hN
        have hres := ih _ hlt _ _ hAi hBj le_rfl
        have hk_eq : kFib i j =
            entropicRuzsaDist (PMF.uniformFinset _ hAi) (PMF.uniformFinset _ hBj) := by
          dsimp only [kFib]; rw [dite_eq_left hAi, dite_eq_left hBj]
        rwa [← hk_eq] at hres
      rcases le_or_gt (entropicRuzsaDist Y₁ Y₂) ε with hcase1 | hcase2
      · have hH_le : pmfEntropy Y₁ + pmfEntropy Y₂ ≤ 48 * entropicRuzsaDist Y₁ Y₂ :=
          hprop13 hY₁_fin hY₂_fin (hcase1.trans (min_le_left _ _))
        have hY_nn : 0 ≤ entropicRuzsaDist Y₁ Y₂ := entropicRuzsaDist_nonneg hY₁_fin hY₂_fin
        have hH_le_C : pmfEntropy Y₁ + pmfEntropy Y₂ ≤ C * entropicRuzsaDist Y₁ Y₂ :=
          hH_le.trans (mul_le_mul_of_nonneg_right h48_le_C hY_nn)
        exact pz_case1_step hC_pos hA hB i₀ hY₁_supp hY₂_supp hY₁_ne0 hY₂_ne0
          hsum_diff hH_le_C hIH_rec
      · have hY_le_k : entropicRuzsaDist Y₁ Y₂ ≤ k :=
          entropicRuzsaDist_map_addMonoidHom_le π hX₁_fin hX₂_fin
        exact pz_case2_step hC_pos hε_pos hCε hA hB i₀ hY₁_supp hY₂_supp
          hsum_diff hY_le_k hcase2 fun i hi j hj _ ↦ hIH_rec i hi j hj

private lemma pz_main_of_pz_actual {C : ℝ} (hC : 0 < C)
    (hactual : ∀ (D : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty),
      ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
        Real.exp (-C * entropicRuzsaDist (PMF.uniformFinset A hA)
          (PMF.uniformFinset B hB)) * (#A : ℝ) * (#B : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) ∧
        (skewDim A' : ℝ) ≤ C * entropicRuzsaDist (PMF.uniformFinset A hA)
          (PMF.uniformFinset B hB) ∧
        (skewDim B' : ℝ) ≤ C * entropicRuzsaDist (PMF.uniformFinset A hA)
          (PMF.uniformFinset B hB))
    {D : ℕ} (A : Finset (Fin D → ℤ)) (K : ℝ) (hA : A.Nonempty) (hK : 2 ≤ K)
    (hσ : (σ[A] : ℝ) ≤ K) :
    ∃ A' ⊆ A, A'.Nonempty ∧ K ^ (-C) * (#A : ℝ) ≤ (#A' : ℝ) ∧
      (skewDim A' : ℝ) ≤ C * Real.log K := by
  have hneg_ne : (-A).Nonempty := by
    obtain ⟨a, ha⟩ := hA; exact ⟨-a, Finset.mem_neg.mpr ⟨a, ha, rfl⟩⟩
  have hunif_neg : PMF.uniformFinset (-A) hneg_ne = (PMF.uniformFinset A hA).map Neg.neg := by
    ext x
    rw [PMF.map_apply, tsum_eq_single (-x) fun y hy ↦ by
      simp [show x ≠ -y from fun h ↦ hy (by rw [h, neg_neg])]]
    simp only [neg_neg, ite_true]
    by_cases hx : x ∈ -A
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_neg.mp hx
      have hmx : -(-a) ∈ A := by simpa using ha
      rw [PMF.uniformFinset_apply_of_mem hneg_ne hx, PMF.uniformFinset_apply_of_mem hA hmx,
        Finset.card_neg]
    · have hmx : -x ∉ A := fun h ↦ hx (Finset.mem_neg.mpr ⟨-x, h, neg_neg x⟩)
      rw [PMF.uniformFinset_apply_of_notMem hneg_ne hx, PMF.uniformFinset_apply_of_notMem hA hmx]
  let k := entropicRuzsaDist (PMF.uniformFinset A hA) (PMF.uniformFinset (-A) hneg_ne)
  have hk_exp : Real.exp k = entropicDoublingFinset A hA := by
    rw [entropicDoublingFinset_def, entropicDoubling_eq_exp_entropicRuzsaDist_neg, ← hunif_neg]
  have hk_le_logK : k ≤ Real.log K := by
    have hexp_le_K : Real.exp k ≤ K := by
      rw [hk_exp]; exact (entropicDoublingFinset_le_addConst hA).trans hσ
    have hlog := Real.log_le_log (Real.exp_pos k) hexp_le_K
    rwa [Real.log_exp] at hlog
  obtain ⟨A', hA'sub, B', hB'sub, hA'ne, _, hcard, hskewA', _⟩ := hactual D A (-A) hA hneg_ne
  have hB'_le_A : (#B' : ℝ) ≤ (#A : ℝ) := by
    have h1 : #B' ≤ #(-A) := Finset.card_le_card hB'sub
    rw [Finset.card_neg] at h1; exact_mod_cast h1
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hcard_mul : Real.exp (-C * k) * (#A : ℝ) * (#A : ℝ) ≤ (#A' : ℝ) * (#A : ℝ) := by
    have h1 : Real.exp (-C * k) * (#A : ℝ) * (#(-A) : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) := hcard
    rw [show (#(-A) : ℝ) = (#A : ℝ) by rw [Finset.card_neg]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hB'_le_A (Nat.cast_nonneg _))
  have hcard_A' : Real.exp (-C * k) * (#A : ℝ) ≤ (#A' : ℝ) :=
    le_of_mul_le_mul_right (by linarith only [hcard_mul]) hA_pos
  have hrpow_le : K ^ (-C) ≤ Real.exp (-C * k) := by
    have hK_pos : 0 < K := by linarith only [hK]
    rw [Real.rpow_def_of_pos hK_pos, mul_comm (Real.log K) (-C)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hk_le_logK (neg_nonpos.mpr hC.le))
  exact ⟨A', hA'sub, hA'ne, (mul_le_mul_of_nonneg_right hrpow_le hA_pos.le).trans hcard_A',
    hskewA'.trans (mul_le_mul_of_nonneg_left hk_le_logK hC.le)⟩

private lemma int_pmfEntropy_add_le_of_small_entropicRuzsaDist
    {ε₀ : ℝ}
    (hprop13 : ∀ {Y₁ Y₂ : PMF ℤ}, Y₁.support.Finite → Y₂.support.Finite →
      entropicRuzsaDist Y₁ Y₂ ≤ ε₀ →
      ∃ (H : AddSubgroup ℤ) (H_fin : Finset ℤ) (_ : (H : Set ℤ) = (H_fin : Set ℤ))
        (hHne : H_fin.Nonempty),
        entropicRuzsaDist Y₁ (PMF.uniformFinset H_fin hHne) ≤ 12 * entropicRuzsaDist Y₁ Y₂ ∧
        entropicRuzsaDist Y₂ (PMF.uniformFinset H_fin hHne) ≤ 12 * entropicRuzsaDist Y₁ Y₂)
    {Y₁ Y₂ : PMF ℤ} (hY₁ : Y₁.support.Finite) (hY₂ : Y₂.support.Finite)
    (hdist : entropicRuzsaDist Y₁ Y₂ ≤ ε₀) :
    pmfEntropy Y₁ + pmfEntropy Y₂ ≤ 48 * entropicRuzsaDist Y₁ Y₂ := by
  obtain ⟨H, H_fin, hH, hHne, h1, h2⟩ := hprop13 hY₁ hY₂ hdist
  have hH_bot : H = ⊥ := addSubgroup_eq_bot_of_finite_int H H_fin hH
  have hH_fin_eq : H_fin = {0} := by
    ext x
    rw [← Finset.mem_coe, ← hH, hH_bot, SetLike.mem_coe, AddSubgroup.mem_bot, Finset.mem_singleton]
  have hu_eq : PMF.uniformFinset H_fin hHne = PMF.pure 0 := by
    ext x
    by_cases hx : x = 0
    · subst hx
      rw [PMF.uniformFinset_apply_of_mem hHne (by rw [hH_fin_eq]; simp),
        show #H_fin = 1 by rw [hH_fin_eq]; simp]; simp
    · rw [PMF.uniformFinset_apply_of_notMem hHne (by rw [hH_fin_eq]; simpa using hx),
        PMF.pure_apply, ite_eq_right hx]
  rw [hu_eq, entropicRuzsaDist_pure_right Y₁ 0] at h1
  rw [hu_eq, entropicRuzsaDist_pure_right Y₂ 0] at h2
  linarith only [h1, h2]

/-- **Bilinear Pálvölgyi–Zhelezov theorem**: there is an absolute constant `C > 0`
such that for any nonempty finite subsets `A, B ⊆ Fin D → ℤ`, there exist nonempty subsets
`A' ⊆ A` and `B' ⊆ B` satisfying `|A'| |B'| ≥ exp(-C d_ent(U_A, U_B)) |A| |B|` and
`skewDim A', skewDim B' ≤ C d_ent(U_A, U_B)`. -/
theorem exists_subsets_card_and_skewDim_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty),
      ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
        Real.exp (-C * entropicRuzsaDist (PMF.uniformFinset A hA)
          (PMF.uniformFinset B hB)) * (#A : ℝ) * (#B : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) ∧
        (skewDim A' : ℝ) ≤ C * entropicRuzsaDist (PMF.uniformFinset A hA)
          (PMF.uniformFinset B hB) ∧
        (skewDim B' : ℝ) ≤ C * entropicRuzsaDist (PMF.uniformFinset A hA)
          (PMF.uniformFinset B hB) := by
  obtain ⟨ε₀, hε₀, hprop13⟩ := exists_eps_subgroup_entropicRuzsaDist_le_twelve_mul
  exact ⟨_, exists_subsets_card_and_skewDim_le_of_small_entropy_bound ε₀ hε₀
    (int_pmfEntropy_add_le_of_small_entropicRuzsaDist fun hY₁ hY₂ h ↦ hprop13 hY₁ hY₂ h)⟩

/-- **Pálvölgyi–Zhelezov theorem**: there is an absolute constant `C > 0` such that
for any finite nonempty subset `A` of an affine coordinate space `V` in `ℤᴰ` with doubling
`σ[A] ≤ K` (`K ≥ 2`), there exists a nonempty subset `A' ⊆ A` with `|A'| ≥ K ^ (-C) |A|` and
`skewDim A' ≤ C log K`. -/
theorem exists_subset_skewDim_le_of_addConst_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (V : AffineCoordSpace D) (A : Finset (Fin D → ℤ))
      (K : ℝ), A.Nonempty → (A : Set (Fin D → ℤ)) ⊆ V → 2 ≤ K → (σ[A] : ℝ) ≤ K →
      ∃ A' ⊆ A, A'.Nonempty ∧ K ^ (-C) * (#A : ℝ) ≤ (#A' : ℝ) ∧
        (skewDim A' : ℝ) ≤ C * Real.log K := by
  obtain ⟨C, hC, hactual⟩ := exists_subsets_card_and_skewDim_le
  refine ⟨C, hC, fun D _ A K hA _ hK hσ ↦ pz_main_of_pz_actual hC hactual A K hA hK hσ⟩

end Section6MainProof

end Papers.arxiv_2306_13403

end
