module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "On the expressive power of
   mod-$p$ linear forms on the Boolean cube", arXiv:2309.14229 (v1),
   https://arxiv.org/abs/2309.14229. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14229.Irreducible
public import Papers.arxiv_2309_14229.Proximity

import Papers.arxiv_2309_14229.ProximityHierarchy
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Close Distributions on Dense Boolean Cube Subsets

Formalization of Section 3.1 and Proposition `\label{Close distributions for all functions
depending on a bounded number of coordinates}` (Section 1.3) of Thomas Karam's preprint
`arXiv:2309.14229v1`.

## Main declarations

- `subsetTV_le_of_eq_irreducibleSupport_of_le_eighteen_mul`,
  `subsetTV_le_of_eq_irreducibleSupport`.
- `exists_irreducibleSupport_condNegentropy_gt`.
- `exists_subfamily_diam_le_of_card_irreducibleSubfamilies_le`.
- `exists_subfamily_diam_le_of_depends_on_le_all_dim`,
  `exists_subfamily_diam_le_of_depends_on_le`.
- `closeDistributions_fin_four_witness`.

## Source correspondence

- `arXiv:2309.14229v1` (`main.tex`):
  - `\label{Establishing proximities in distribution}`:
    `subsetTV_le_of_eq_irreducibleSupport_of_le_eighteen_mul`,
    `subsetTV_le_of_eq_irreducibleSupport`,
    `exists_irreducibleSupport_condNegentropy_gt`.
  - `\label{Close distributions for all forms with bounded support}`:
    `exists_subfamily_diam_le_of_card_irreducibleSubfamilies_le`.
  - `\label{Close distributions for all functions depending on a bounded number of coordinates}`:
    `exists_subfamily_diam_le_of_depends_on_le`,
    `exists_subfamily_diam_le_of_depends_on_le_all_dim`.

## Formalization Notes

- In the proof of `\label{Establishing proximities in distribution}`, the bound
  `J_A(T \ I | I) ≤ 2kη` is claimed by applying `\label{Low conditional negentropy}` to
  `(T \ I, I)`. Since `#(T \ I) + #I` can exceed `k`, this bound can fail when `#I > k`
  (`exists_irreducibleSupport_condNegentropy_gt` gives a counterexample on
  `Fin 5 → Bool` with `k = 2`). Conditioning instead on `T ∩ I` makes
  `1 ≤ #(T \ I) + #(T ∩ I) = #T ≤ k`, so the proposition holds as stated
  (`subsetTV_le_of_eq_irreducibleSupport`).
-/

@[expose] public section

open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2309_14229

open BooleanCube
/-! ### 1. Establishing Proximities in Distribution -/

section EstablishingProximities

private lemma subsetTV_restrict_congr {ι κ : Type*} [DecidableEq κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (B : Finset (ι → Bool)) (hB : B.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    {I₁ I₂ : Finset κ} (hI : I₁ = I₂) :
    subsetTV A hA B hB (fun x (a : I₁) ↦ f a.1 x) =
      subsetTV A hA B hB (fun x (a : I₂) ↦ f a.1 x) := by subst hI; rfl

private def restrictSplitEquiv {κ : Type*} [DecidableEq κ] (D : κ → Type*) (T I : Finset κ) :
    (∀ a : T, D a.1) ≃ (∀ a : ↥(T \ I), D a.1) × (∀ b : ↥(T ∩ I), D b.1) where
  toFun g :=
    (fun a ↦ g ⟨a.1, Finset.sdiff_subset a.2⟩, fun b ↦ g ⟨b.1, Finset.inter_subset_left b.2⟩)
  invFun p c := if hc : c.1 ∈ T \ I then p.1 ⟨c.1, hc⟩
    else p.2 ⟨c.1, Finset.mem_inter.mpr
      ⟨c.2, by by_contra hcI; exact hc (Finset.mem_sdiff.mpr ⟨c.2, hcI⟩)⟩⟩
  left_inv g := by ext ⟨c, _⟩; by_cases hcS : c ∈ T \ I <;> simp [hcS]
  right_inv p := by
    ext1
    · ext ⟨a, ha⟩; simp [ha]
    · ext ⟨b, hb⟩; simp [Finset.disjoint_right.mp (disjoint_sdiff_self_left.mono_right
        Finset.inter_subset_right) hb]

private lemma filter_eq_nonempty_of_lt_subsetProb {ι β : Type*} [Countable ι] [DecidableEq β]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (V : (ι → Bool) → β) (y : β)
    {c : ℝ} (hc : 0 ≤ c) (hlt : c < subsetProb A hA (fun x ↦ V x = y)) :
    (A.filter fun x ↦ V x = y).Nonempty := by
  have hp : 0 < subsetProb A hA (fun x ↦ V x = y) := lt_of_le_of_lt hc hlt
  rwa [subsetProb_eq_card_filter_div, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hA.card_pos),
    Nat.cast_pos, Finset.card_pos] at hp

private lemma sum_subsetProb_filter_eq {ι α β : Type*} [Countable ι] [Fintype α]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (U : (ι → Bool) → α) (V : (ι → Bool) → β)
    (y : β) : ∑ u : α, subsetProb A hA (fun x ↦ U x = u ∧ V x = y) =
      subsetProb A hA (fun x ↦ V x = y) := by
  classical
  simp_rw [subsetProb_eq_card_filter_div, ← Finset.sum_div]; congr 1
  simp_rw [show ∀ u : α, (A.filter fun x ↦ U x = u ∧ V x = y) =
      (A.filter fun x ↦ V x = y).filter fun x ↦ U x = u from
    fun u ↦ by ext x; simp only [Finset.mem_filter]; tauto]
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := U) (s := A.filter fun x ↦ V x = y)
    (t := (Finset.univ : Finset α)) fun _ _ ↦ Finset.mem_univ _).symm

private lemma mul_subsetPushPMF_filter_toReal {ι α β : Type*} [Countable ι] [DecidableEq β]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (U : (ι → Bool) → α) (V : (ι → Bool) → β)
    (y : β) (hy : (A.filter fun x ↦ V x = y).Nonempty) (u : α) :
    subsetProb A hA (fun x ↦ V x = y) * ((subsetPushPMF (A.filter fun x ↦ V x = y) hy U) u).toReal =
      subsetProb A hA (fun x ↦ U x = u ∧ V x = y) := by
  classical
  rw [subsetPushPMF_toReal_apply]; simp_rw [subsetProb_eq_card_filter_div]
  rw [show ((A.filter fun x ↦ V x = y).filter fun x ↦ U x = u) =
      A.filter fun x ↦ U x = u ∧ V x = y by ext x; simp only [Finset.mem_filter]; tauto]
  have hne : (#(A.filter fun x ↦ V x = y) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.card_pos.ne'
  field_simp [hne]

private lemma pmfTV_cond_uniform_le_of_disjoint_irreducibleSupport {ι κ : Type*} [Countable ι]
    [Fintype κ] [DecidableEq κ] {D : κ → Type*} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    {η : ℝ} (hη : 0 < η) {k : ℕ} (f : ∀ a : κ, (ι → Bool) → D a)
    (A : Finset (ι → Bool)) (hA : A.Nonempty) {S I' : Finset κ} (hSI' : Disjoint S I')
    (hS : S.Nonempty) (hSI'k : #S + #I' ≤ k)
    (hSI : Disjoint S (irreducibleSupport A hA f k η)) (y : ∀ b : I', D b.1)
    (hy_gt : η ^ ((1 : ℝ) / 2) < subsetProb A hA (fun x ↦ (fun b : I' ↦ f b.1 x) = y)) :
    let V : (ι → Bool) → (∀ b : I', D b.1) := fun x b ↦ f b.1 x
    let U : (ι → Bool) → (∀ a : S, D a.1) := fun x a ↦ f a.1 x
    have hy_ne : (A.filter fun x ↦ V x = y).Nonempty :=
      filter_eq_nonempty_of_lt_subsetProb A hA V y (Real.rpow_nonneg hη.le _) hy_gt
    have _ : Nonempty (∀ a : S, D a.1) := ⟨U (Classical.choose hA)⟩
    pmfTV (subsetPushPMF (A.filter fun x ↦ V x = y) hy_ne U)
        (PMF.uniformFintype (∀ a : S, D a.1)) ≤ 2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) := by
  intro V U hy_ne _; set A_y := A.filter fun x ↦ V x = y
  have hneg_eq : InformationTheory.pmfNegentropyReal (subsetPushPMF A_y hy_ne U) =
      subsetFamilyNegentropy A_y hy_ne f S := by
    rw [subsetFamilyNegentropy_eq_subsetNegentropy, subsetNegentropy_def, subsetPushPMF_def]
  have hcond : subsetFamilyCondNegentropy A hA f S I' ≤ 2 * (k : ℝ) * η :=
    (subsetFamilyCondNegentropy_le_of_disjoint_irreducibleSupport A hA f hη hSI'
      (le_trans hS.card_pos (Nat.le_add_right _ _)) hSI'k hSI).trans
      (mul_le_mul_of_nonneg_right (by linarith) hη.le)
  have hmul_le : η ^ ((1 : ℝ) / 2) * subsetFamilyNegentropy A_y hy_ne f S ≤ 2 * (k : ℝ) * η :=
    calc η ^ ((1 : ℝ) / 2) * subsetFamilyNegentropy A_y hy_ne f S
        ≤ subsetProb A hA (fun x ↦ V x = y) * subsetFamilyNegentropy A_y hy_ne f S :=
          mul_le_mul_of_nonneg_right hy_gt.le (subsetFamilyNegentropy_nonneg _ _ _ _)
      _ = (#A_y : ℝ) / #A * subsetFamilyNegentropy A_y hy_ne f S := by
          rw [subsetProb_eq_card_filter_div]
      _ ≤ 2 * (k : ℝ) * η :=
          (mul_subsetFamilyNegentropy_cond_le_subsetFamilyCondNegentropy A hA f S I' y hy_ne).trans
            hcond
  have hJ_le : subsetFamilyNegentropy A_y hy_ne f S ≤ 2 * (k : ℝ) * η ^ ((1 : ℝ) / 2) := by
    refine le_of_mul_le_mul_left (hmul_le.trans_eq ?_) (Real.rpow_pos_of_pos hη _)
    calc 2 * (k : ℝ) * η = 2 * (k : ℝ) * (η ^ ((1 : ℝ) / 2) * η ^ ((1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hη]; norm_num
      _ = η ^ ((1 : ℝ) / 2) * (2 * (k : ℝ) * η ^ ((1 : ℝ) / 2)) := by ring
  have hsqrt : Real.sqrt (4 * (k : ℝ) * η ^ ((1 : ℝ) / 2)) =
      2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) := by
    rw [show 4 * (k : ℝ) * η ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ 2 * ((k : ℝ) * η ^ ((1 : ℝ) / 2)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_mul (Nat.cast_nonneg k),
      Real.sqrt_eq_rpow (η ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hη.le]; norm_num; ring
  exact (pmfTV_uniformFintype_le_sqrt _).trans
    (hneg_eq ▸ (Real.sqrt_le_sqrt (by linarith)).trans_eq hsqrt)

private lemma fiber_tv_sum_le {ι κ : Type*} [Countable ι] [Fintype κ] [DecidableEq κ]
    {D : κ → Type*} [∀ a, Fintype (D a)] {k : ℕ} {η : ℝ} (hη : 0 < η)
    (f : ∀ a : κ, (ι → Bool) → D a) (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (B : Finset (ι → Bool)) (hB : B.Nonempty) {S I' : Finset κ} (hSI' : Disjoint S I')
    (hS : S.Nonempty) (hSI'k : #S + #I' ≤ k)
    (hSIA : Disjoint S (irreducibleSupport A hA f k η))
    (hSIB : Disjoint S (irreducibleSupport B hB f k η)) (y : ∀ b : I', D b.1) :
    let U : (ι → Bool) → (∀ a : S, D a.1) := fun x a ↦ f a.1 x
    let V : (ι → Bool) → (∀ b : I', D b.1) := fun x b ↦ f b.1 x
    (∑ u : (∀ a : S, D a.1), |subsetProb A hA (fun x ↦ U x = u ∧ V x = y) -
        subsetProb B hB (fun x ↦ U x = u ∧ V x = y)|) ≤
      |subsetProb A hA (fun x ↦ V x = y) - subsetProb B hB (fun x ↦ V x = y)| +
        2 * η ^ ((1 : ℝ) / 2) + (subsetProb A hA (fun x ↦ V x = y) +
          subsetProb B hB (fun x ↦ V x = y)) * (2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4)) := by
  classical
  intro U V
  set pA := subsetProb A hA (fun x ↦ V x = y)
  set pB := subsetProb B hB (fun x ↦ V x = y)
  by_cases hlow : pA ≤ η ^ ((1 : ℝ) / 2) ∨ pB ≤ η ^ ((1 : ℝ) / 2)
  · have hsum_le : (∑ u : (∀ a : S, D a.1), |subsetProb A hA (fun x ↦ U x = u ∧ V x = y) -
        subsetProb B hB (fun x ↦ U x = u ∧ V x = y)|) ≤ pA + pB :=
      (Finset.sum_le_sum fun u _ ↦ by
        simpa [abs_of_nonneg (subsetProb_nonneg _ _ _)] using
          abs_sub (subsetProb A hA (fun x ↦ U x = u ∧ V x = y))
            (subsetProb B hB (fun x ↦ U x = u ∧ V x = y))).trans_eq
        (by rw [Finset.sum_add_distrib, sum_subsetProb_filter_eq, sum_subsetProb_filter_eq])
    have hAB : pA + pB ≤ |pA - pB| + 2 * η ^ ((1 : ℝ) / 2) := by
      rcases hlow with h1 | h1
      · linarith [abs_sub_comm pA pB ▸ le_abs_self (pB - pA)]
      · linarith [le_abs_self (pA - pB)]
    have htail : 0 ≤ (pA + pB) * (2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4)) :=
      mul_nonneg (add_nonneg (subsetProb_nonneg _ _ _) (subsetProb_nonneg _ _ _)) (by positivity)
    linarith
  · rw [not_or, not_le, not_le] at hlow
    have hAy := filter_eq_nonempty_of_lt_subsetProb A hA V y (Real.rpow_nonneg hη.le _) hlow.1
    have hBy := filter_eq_nonempty_of_lt_subsetProb B hB V y (Real.rpow_nonneg hη.le _) hlow.2
    have _ : Nonempty (∀ a : S, D a.1) := ⟨U (Classical.choose hA)⟩
    let pA_u := subsetPushPMF (A.filter fun x ↦ V x = y) hAy U
    let pB_u := subsetPushPMF (B.filter fun x ↦ V x = y) hBy U
    let u₀ := PMF.uniformFintype (∀ a : S, D a.1)
    have hpt : ∀ u : (∀ a : S, D a.1), |subsetProb A hA (fun x ↦ U x = u ∧ V x = y) -
        subsetProb B hB (fun x ↦ U x = u ∧ V x = y)| ≤
        pA * |(pA_u u).toReal - (u₀ u).toReal| + |pA - pB| * (u₀ u).toReal +
          pB * |(pB_u u).toReal - (u₀ u).toReal| := fun u ↦ by
      rw [← mul_subsetPushPMF_filter_toReal A hA U V y hAy u,
        ← mul_subsetPushPMF_filter_toReal B hB U V y hBy u,
        show pA * (pA_u u).toReal - pB * (pB_u u).toReal = pA * ((pA_u u).toReal - (u₀ u).toReal) +
          (pA - pB) * (u₀ u).toReal + pB * ((u₀ u).toReal - (pB_u u).toReal) by ring]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
      rw [abs_mul, abs_of_nonneg (subsetProb_nonneg _ _ _), abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg, abs_mul, abs_of_nonneg (subsetProb_nonneg _ _ _),
        abs_sub_comm (u₀ u).toReal]
    have hsum_step : (∑ u : (∀ a : S, D a.1), |subsetProb A hA (fun x ↦ U x = u ∧ V x = y) -
        subsetProb B hB (fun x ↦ U x = u ∧ V x = y)|) ≤
        pA * pmfTV pA_u u₀ + |pA - pB| + pB * pmfTV pB_u u₀ :=
      (Finset.sum_le_sum fun u _ ↦ hpt u).trans_eq (by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, pmfTV_def,
          PMF.sum_toReal_eq_one, mul_one])
    have htvA :=
      pmfTV_cond_uniform_le_of_disjoint_irreducibleSupport hη f A hA hSI' hS hSI'k hSIA y hlow.1
    have htvB :=
      pmfTV_cond_uniform_le_of_disjoint_irreducibleSupport hη f B hB hSI' hS hSI'k hSIB y hlow.2
    have hhalf_nn : 0 ≤ 2 * η ^ ((1 : ℝ) / 2) := mul_nonneg zero_le_two (Real.rpow_nonneg hη.le _)
    linarith [mul_le_mul_of_nonneg_left htvA (subsetProb_nonneg A hA (fun x ↦ V x = y)),
      mul_le_mul_of_nonneg_left htvB (subsetProb_nonneg B hB (fun x ↦ V x = y))]

private lemma subsetTV_le_of_opaque_support {ι κ : Type*} [Countable ι] [Fintype κ] [DecidableEq κ]
    {D : κ → Type*} [∀ a, Fintype (D a)] {k D₀ : ℕ} (hk : 1 ≤ k) (hD₀ : 1 ≤ D₀)
    {η : ℝ} (hη : 0 < η) (f : ∀ a : κ, (ι → Bool) → D a)
    (hcard : ∀ a, Fintype.card (D a) ≤ D₀) (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (B : Finset (ι → Bool)) (hB : B.Nonempty) (I : Finset κ)
    (hIA : I = irreducibleSupport A hA f k η) (hIB : I = irreducibleSupport B hB f k η)
    (hTV : subsetTV A hA B hB (fun x (a : I) ↦ f a.1 x) ≤ 18 * η) {T : Finset κ} (hTk : #T ≤ k) :
    subsetTV A hA B hB (fun x (a : T) ↦ f a.1 x) ≤
      10 * (D₀ : ℝ) ^ k * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) := by
  set R : ℝ := 10 * (D₀ : ℝ) ^ k * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4)
  by_cases hR2 : 2 ≤ R
  · rw [subsetTV_def]; exact (pmfTV_le_two _ _).trans hR2
  push Not at hR2
  have hD₀_ge1 : (1 : ℝ) ≤ (D₀ : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hD₀)
  have hk_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have h1_DK : 1 ≤ (D₀ : ℝ) ^ k * Real.sqrt (k : ℝ) := one_le_mul_of_one_le_of_one_le hD₀_ge1 hk_ge1
  set q : ℝ := η ^ ((1 : ℝ) / 4); have hq_pos : 0 < q := Real.rpow_pos_of_pos hη _
  have hq_lt : q < 1 / 5 := by have hle : 10 * q ≤ R := by dsimp only [R, q]; nlinarith
                               linarith
  have hη_half : η ^ ((1 : ℝ) / 2) = q ^ 2 := by
    dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num
  have hη_eq : η = q ^ 4 := by
    dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num
  have ht1 : 18 * η ≤ (D₀ : ℝ) ^ k * Real.sqrt (k : ℝ) * q := by
    rw [hη_eq]; have hq3 : q ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hq_pos.le hq_lt.le 3
    nlinarith [show q ^ 4 = q ^ 3 * q by ring]
  rcases (T \ I).eq_empty_or_nonempty with hS_empty | hS_ne
  · have hTI : T ⊆ I := Finset.sdiff_eq_empty_iff_subset.mp hS_empty
    let proj : (∀ a : I, D a.1) → (∀ a : T, D a.1) := fun y a ↦ y ⟨a.1, hTI a.2⟩
    have hTV_T : subsetTV A hA B hB (fun x (a : T) ↦ f a.1 x) ≤ 18 * η := by
      rw [show (fun x (a : T) ↦ f a.1 x) = proj ∘ (fun x (a : I) ↦ f a.1 x) from rfl]
      exact (subsetTV_comp_le A hA B hB (fun x (a : I) ↦ f a.1 x) proj).trans hTV
    exact hTV_T.trans (ht1.trans (by
      have hnn : 0 ≤ (D₀ : ℝ) ^ k * Real.sqrt (k : ℝ) * q := by positivity
      dsimp only [R, q]; linarith))
  · have hSI : Disjoint (T \ I) I := disjoint_sdiff_self_left
    have hSI' : Disjoint (T \ I) (T ∩ I) := hSI.mono_right Finset.inter_subset_right
    have hSI'k : #(T \ I) + #(T ∩ I) ≤ k := (Finset.card_sdiff_add_card_inter T I).le.trans hTk
    let U : (ι → Bool) → (∀ a : ↥(T \ I), D a.1) := fun x a ↦ f a.1 x
    let V : (ι → Bool) → (∀ b : ↥(T ∩ I), D b.1) := fun x b ↦ f b.1 x
    let e := restrictSplitEquiv D T I
    have hTV_eq : subsetTV A hA B hB (fun x (a : T) ↦ f a.1 x) =
        subsetTV A hA B hB (fun x ↦ (U x, V x)) := by
      refine le_antisymm ?_ ?_
      · rw [show (fun x (a : T) ↦ f a.1 x) = e.symm ∘ (fun x ↦ (U x, V x)) from by
          funext x ⟨c, hc⟩
          simp only [Function.comp_apply, U, V, e, restrictSplitEquiv, Equiv.coe_fn_symm_mk]
          split_ifs <;> rfl]
        exact subsetTV_comp_le A hA B hB (fun x ↦ (U x, V x)) e.symm
      · rw [show (fun x ↦ (U x, V x)) = e ∘ (fun x (a : T) ↦ f a.1 x) from rfl]
        exact subsetTV_comp_le A hA B hB (fun x (a : T) ↦ f a.1 x) e
    have hTV_V : subsetTV A hA B hB V ≤ 18 * η := by
      let projI : (∀ a : I, D a.1) → (∀ b : ↥(T ∩ I), D b.1) :=
        fun y b ↦ y ⟨b.1, Finset.inter_subset_right b.2⟩
      rw [show V = projI ∘ (fun x (a : I) ↦ f a.1 x) from rfl]
      exact (subsetTV_comp_le A hA B hB (fun x (a : I) ↦ f a.1 x) projI).trans hTV
    let pA_V : (∀ b : ↥(T ∩ I), D b.1) → ℝ := fun y ↦ subsetProb A hA (fun x ↦ V x = y)
    let pB_V : (∀ b : ↥(T ∩ I), D b.1) → ℝ := fun y ↦ subsetProb B hB (fun x ↦ V x = y)
    have hsum_pA : ∑ y, pA_V y = 1 := by
      simp_rw [pA_V, ← subsetPushPMF_toReal_apply]; exact PMF.sum_toReal_eq_one _
    have hsum_pB : ∑ y, pB_V y = 1 := by
      simp_rw [pB_V, ← subsetPushPMF_toReal_apply]; exact PMF.sum_toReal_eq_one _
    have hcard_I' : (Fintype.card (∀ b : ↥(T ∩ I), D b.1) : ℝ) ≤ (D₀ : ℝ) ^ k := by
      exact_mod_cast (by
        rw [Fintype.card_pi]; have h2 : ∏ _b : ↥(T ∩ I), D₀ = D₀ ^ #(T ∩ I) := by simp
        exact ((Finset.prod_le_prod fun b _ ↦ hcard b.1).trans_eq h2).trans
          (Nat.pow_le_pow_right hD₀ ((Finset.card_le_card Finset.inter_subset_left).trans hTk)))
    have hTV_split : subsetTV A hA B hB (fun x ↦ (U x, V x)) = ∑ y, ∑ u,
        |subsetProb A hA (fun x ↦ U x = u ∧ V x = y) -
          subsetProb B hB (fun x ↦ U x = u ∧ V x = y)| := by
      rw [subsetTV_eq_sum_abs, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [Prod.ext_iff]
    have htot : subsetTV A hA B hB (fun x (a : T) ↦ f a.1 x) ≤
        18 * η + 2 * (D₀ : ℝ) ^ k * η ^ ((1 : ℝ) / 2) + 4 * Real.sqrt (k : ℝ) * q := by
      rw [hTV_eq, hTV_split]
      calc ∑ y, ∑ u, |subsetProb A hA (fun x ↦ U x = u ∧ V x = y) -
              subsetProb B hB (fun x ↦ U x = u ∧ V x = y)|
          ≤ ∑ y, (|pA_V y - pB_V y| + 2 * η ^ ((1 : ℝ) / 2) +
              (pA_V y + pB_V y) * (2 * Real.sqrt (k : ℝ) * q)) :=
            Finset.sum_le_sum fun y _ ↦ fiber_tv_sum_le hη f A hA B hB hSI' hS_ne hSI'k
              (hIA ▸ hSI) (hIB ▸ hSI) y
        _ = subsetTV A hA B hB V +
              (Fintype.card (∀ b : ↥(T ∩ I), D b.1) : ℝ) * (2 * η ^ ((1 : ℝ) / 2)) +
              ((∑ y, pA_V y) + ∑ y, pB_V y) * (2 * Real.sqrt (k : ℝ) * q) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_add_distrib, show ∑ y, |pA_V y - pB_V y| =
                subsetTV A hA B hB V from (subsetTV_eq_sum_abs A hA B hB V).symm]
        _ ≤ 18 * η + 2 * (D₀ : ℝ) ^ k * η ^ ((1 : ℝ) / 2) + 4 * Real.sqrt (k : ℝ) * q := by
            have hcm : (Fintype.card (∀ b : ↥(T ∩ I), D b.1) : ℝ) * (2 * η ^ ((1 : ℝ) / 2)) ≤
                2 * (D₀ : ℝ) ^ k * η ^ ((1 : ℝ) / 2) :=
              (mul_le_mul_of_nonneg_right hcard_I'
                (mul_nonneg zero_le_two (Real.rpow_nonneg hη.le _))).trans_eq (by ring)
            rw [hsum_pA, hsum_pB]; linarith
    have ht2 : 2 * (D₀ : ℝ) ^ k * η ^ ((1 : ℝ) / 2) ≤ (D₀ : ℝ) ^ k * Real.sqrt (k : ℝ) * q := by
      rw [hη_half]
      have h1 : (D₀ : ℝ) ^ k * (2 * q ^ 2) ≤ (D₀ : ℝ) ^ k * q :=
        mul_le_mul_of_nonneg_left (by nlinarith [show q ^ 2 = q * q by ring]) (by positivity)
      nlinarith [hk_ge1, mul_nonneg (by positivity : (0 : ℝ) ≤ (D₀ : ℝ) ^ k) hq_pos.le]
    have ht3 : 4 * Real.sqrt (k : ℝ) * q ≤ 4 * (D₀ : ℝ) ^ k * Real.sqrt (k : ℝ) * q := by
      have hnn : 0 ≤ Real.sqrt (k : ℝ) * q := mul_nonneg (Real.sqrt_nonneg _) hq_pos.le
      nlinarith [hD₀_ge1]
    exact htot.trans (by linarith)

/-- Quantitative distributional proximity bound on all `T` with `#T ≤ k` given equal irreducible
supports and total variation distance at most `18 * η` on the common irreducible support. -/
theorem subsetTV_le_of_eq_irreducibleSupport_of_le_eighteen_mul
    {ι κ : Type*} [Countable ι] [Fintype κ] [DecidableEq κ] {D : κ → Type*} [∀ a, Fintype (D a)]
    {k D₀ : ℕ} (hk : 1 ≤ k) (hD₀ : 1 ≤ D₀) {η : ℝ} (hη : 0 < η)
    (f : ∀ a : κ, (ι → Bool) → D a) (hcard : ∀ a, Fintype.card (D a) ≤ D₀)
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (B : Finset (ι → Bool)) (hB : B.Nonempty)
    (hI : irreducibleSupport A hA f k η = irreducibleSupport B hB f k η)
    (hTV : subsetTV A hA B hB (fun x (a : irreducibleSupport A hA f k η) ↦ f a.1 x) ≤ 18 * η)
    {T : Finset κ} (hTk : #T ≤ k) : subsetTV A hA B hB (fun x (a : T) ↦ f a.1 x) ≤
      10 * (D₀ : ℝ) ^ k * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) :=
  subsetTV_le_of_opaque_support hk hD₀ hη f hcard A hA B hB
    (irreducibleSupport A hA f k η) rfl hI hTV hTk

/-- Quantitative distributional proximity bound on all `T` with `#T ≤ k` given equal irreducible
supports and total variation distance at most `η` on the common irreducible support. -/
theorem subsetTV_le_of_eq_irreducibleSupport
    {ι κ : Type*} [Countable ι] [Fintype κ] [DecidableEq κ] {D : κ → Type*} [∀ a, Fintype (D a)]
    {k D₀ : ℕ} (hk : 1 ≤ k) (hD₀ : 1 ≤ D₀) {η : ℝ} (hη : 0 < η)
    (f : ∀ a : κ, (ι → Bool) → D a) (hcard : ∀ a, Fintype.card (D a) ≤ D₀)
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (B : Finset (ι → Bool)) (hB : B.Nonempty)
    (hI : irreducibleSupport A hA f k η = irreducibleSupport B hB f k η)
    (hTV : subsetTV A hA B hB (fun x (a : irreducibleSupport A hA f k η) ↦ f a.1 x) ≤ η)
    {T : Finset κ} (hTk : #T ≤ k) : subsetTV A hA B hB (fun x (a : T) ↦ f a.1 x) ≤
      10 * (D₀ : ℝ) ^ k * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) :=
  subsetTV_le_of_eq_irreducibleSupport_of_le_eighteen_mul hk hD₀ hη f hcard A hA B hB hI
    (hTV.trans (by linarith)) hTk

end EstablishingProximities

/-! ### 2. Proof-Step Erratum Witness for Establishing Proximities -/

section ErratumWitness

private def pairBoolEquiv {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (∀ _a : ({i, j} : Finset (Fin n)), Bool) ≃ Bool × Bool where
  toFun g := (g ⟨i, by simp⟩, g ⟨j, by simp⟩)
  invFun p a := if a.1 = i then p.1 else p.2
  left_inv g := by
    ext ⟨a, ha⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [hij.symm]
  right_inv _ := by ext <;> simp [hij.symm]

private lemma subsetUniformPMF_map_coord_eq_uniform {n : ℕ}
    (A : Finset (Fin n → Bool)) (hA : A.Nonempty) (hcardA : #A = 4) (i : Fin n)
    (hcount : ∀ b : Bool, #(A.filter fun x ↦ x i = b) = 2) :
    (subsetUniformPMF A hA).map (fun x ↦ x i) = PMF.uniformFintype Bool := by
  classical
  ext b
  rw [PMF.uniformFintype_apply, Fintype.card_bool, PMF.map_apply, tsum_eq_sum (s := A)
    fun x hx ↦ by by_cases hb : b = x i <;> simp [subsetUniformPMF_apply, hx, hb]]
  trans (∑ x ∈ A, if x i = b then (#A : ℝ≥0∞)⁻¹ else 0)
  · exact Finset.sum_congr rfl fun x hx ↦ by
      by_cases hb : b = x i <;> simp [subsetUniformPMF_apply, hx, hb, eq_comm]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount b, hcardA]; norm_num
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma subsetFamilyNegentropy_pair_const_eq_log_two {n : ℕ}
    (A : Finset (Fin n → Bool)) (hA : A.Nonempty) {i j : Fin n} (hij : i ≠ j)
    (heq : ∀ x ∈ A, x i = x j)
    (hunif : (subsetUniformPMF A hA).map (fun x ↦ x i) = PMF.uniformFintype Bool) :
    subsetFamilyNegentropy A hA (coordBoolFamily (Fin n)) {i, j} = Real.log 2 := by
  classical
  let e := pairBoolEquiv hij
  rw [subsetFamilyNegentropy_eq_subsetNegentropy, ← subsetNegentropy_comp_equiv _ _ _ e,
    show (e ∘ fun x (a : ({i, j} : Finset (Fin n))) ↦ coordBoolFamily (Fin n) a.1 x) =
      fun x ↦ (x i, x j) from rfl, subsetNegentropy_eq_log_card_sub, subsetEntropy_def,
    InformationTheory.pmfShannonEntropyReal_def, Fintype.card_prod, Fintype.card_bool]
  have hprob : ∀ p : Bool × Bool, (((subsetUniformPMF A hA).map fun x ↦ (x i, x j)) p).toReal =
      if p.1 = p.2 then (2 : ℝ)⁻¹ else 0 := fun ⟨b₀, b₁⟩ ↦ by
    rw [subsetUniformPMF_map_apply_toReal]
    by_cases hb : b₀ = b₁
    · subst hb
      have hfilt : (A.filter fun x ↦ (x i, x j) = (b₀, b₀)) = A.filter fun x ↦ x i = b₀ := by
        ext x; simp only [Finset.mem_filter, Prod.mk.injEq]
        exact ⟨fun ⟨hx, hxi, _⟩ ↦ ⟨hx, hxi⟩, fun ⟨hx, hxi⟩ ↦ ⟨hx, hxi, (heq x hx).symm.trans hxi⟩⟩
      have hi_half : (#(A.filter fun x ↦ x i = b₀) : ℝ) / #A = (2 : ℝ)⁻¹ := by
        have hm := congrArg (fun r : PMF Bool ↦ (r b₀).toReal) hunif
        rw [subsetUniformPMF_map_apply_toReal, PMF.uniformFintype_apply, Fintype.card_bool] at hm
        simpa using hm
      rw [hfilt, hi_half]; simp
    · have hfilt : (A.filter fun x ↦ (x i, x j) = (b₀, b₁)) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, Prod.mk.injEq]
        intro hx hxi hxj; exact hb (by rw [← hxi, heq x hx, hxj])
      rw [hfilt]; simp [hb]
  simp_rw [hprob, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Real.negMulLog_zero, Bool.true_eq_false,
    zero_add, add_zero]
  rw [Real.negMulLog, Real.log_inv, show ((2 * 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring

private lemma subsetFamilyNegentropy_pair_zero_of_injOn {n : ℕ}
    (A : Finset (Fin n → Bool)) (hA : A.Nonempty) (hcardA : #A = 4) {i j : Fin n} (hij : i ≠ j)
    (hinj : Set.InjOn (fun x : Fin n → Bool ↦ (x i, x j)) (A : Set (Fin n → Bool))) :
    subsetFamilyNegentropy A hA (coordBoolFamily (Fin n)) {i, j} = 0 := by
  classical
  let e := pairBoolEquiv hij
  rw [subsetFamilyNegentropy_eq_subsetNegentropy, ← subsetNegentropy_comp_equiv _ _ _ e,
    show (e ∘ fun x (a : ({i, j} : Finset (Fin n))) ↦ coordBoolFamily (Fin n) a.1 x) =
      fun x ↦ (x i, x j) from rfl, subsetNegentropy_eq_log_card_sub,
    subsetEntropy_of_injOn A hA _ hinj, hcardA, Fintype.card_prod, Fintype.card_bool]; norm_num

private lemma mem_irreducibleSubfamilies_pair_of_single_zero {n : ℕ}
    (A : Finset (Fin n → Bool)) (hA : A.Nonempty) {k : ℕ} (hk : 2 ≤ k) (η : ℝ)
    {i j : Fin n} (hij : i ≠ j)
    (hJi : subsetFamilyNegentropy A hA (coordBoolFamily (Fin n)) {i} = 0)
    (hJj : subsetFamilyNegentropy A hA (coordBoolFamily (Fin n)) {j} = 0)
    (hJij : η ≤ subsetFamilyNegentropy A hA (coordBoolFamily (Fin n)) {i, j}) :
    ({i, j} : Finset (Fin n)) ∈ irreducibleSubfamilies A hA (coordBoolFamily (Fin n)) k η := by
  rw [mem_irreducibleSubfamilies_iff, isIrreducibleSubfamily_iff]
  refine ⟨by rw [Finset.card_pair hij]; exact hk, ⟨Finset.insert_nonempty _ _,
    Or.inr ⟨by rw [Finset.card_pair hij]; exact one_lt_two, fun t P ht hne hdj hU ↦ ?_⟩⟩⟩
  have hP_sub : ∀ a : Fin t, P a = {i} ∨ P a = {j} := fun a ↦ by
    obtain ⟨b, hba⟩ : ∃ b : Fin t, b ≠ a := ⟨if a.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩,
      by intro h; split_ifs at h with h0 <;> simp_all [Fin.ext_iff]⟩
    have hPa := hU ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ a)
    have hPb := hU ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ b)
    have hsum_card : #(P a) + #(P b) ≤ 2 := by
      rw [← Finset.card_union_of_disjoint (hdj hba.symm)]
      exact (Finset.card_le_card (Finset.union_subset hPa hPb)).trans (by rw [Finset.card_pair hij])
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
      (by have := (hne a).card_pos; have := (hne b).card_pos; omega : #(P a) = 1)
    rcases (by simpa using hPa (hc ▸ Finset.mem_singleton_self c) : c = i ∨ c = j) with
        rfl | rfl <;> [exact Or.inl hc; exact Or.inr hc]
  rw [Finset.sum_eq_zero fun a _ ↦ by rcases hP_sub a with ha | ha <;> rw [ha] <;> assumption,
    sub_zero]; exact hJij

private lemma not_isIrreducibleSubfamily_pair_of_zero {n : ℕ}
    (A : Finset (Fin n → Bool)) (hA : A.Nonempty) {η : ℝ} (hη : 0 < η) {i j : Fin n} (hij : i ≠ j)
    (hJi : subsetFamilyNegentropy A hA (coordBoolFamily (Fin n)) {i} = 0)
    (hJj : subsetFamilyNegentropy A hA (coordBoolFamily (Fin n)) {j} = 0)
    (hJij : subsetFamilyNegentropy A hA (coordBoolFamily (Fin n)) {i, j} = 0) :
    ¬ IsIrreducibleSubfamily A hA (coordBoolFamily (Fin n)) η {i, j} := by
  rw [isIrreducibleSubfamily_iff]; rintro ⟨_, ⟨_, ha, _⟩ | ⟨_, hall⟩⟩
  · have := congrArg Finset.card ha; rw [Finset.card_pair hij, Finset.card_singleton] at this; omega
  · let P : Fin 2 → Finset (Fin n) := fun a ↦ if a = 0 then {i} else {j}
    have hpart := hall 2 P le_rfl (fun a ↦ by fin_cases a <;> simp [P])
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [P, hij.symm])
      (by ext x; simp [Fin.exists_fin_two, P])
    rw [Fin.sum_univ_two] at hpart; simp only [P, ↓reduceIte, Fin.isValue, one_ne_zero] at hpart
    rw [hJij, hJi, hJj] at hpart; linarith

private lemma irreducibleSubfamilies_two_eq_of_singletons_zero {n : ℕ}
    (A : Finset (Fin n → Bool)) (hA : A.Nonempty) {η : ℝ} (hη : 0 < η)
    (hJ1 : ∀ i : Fin n, subsetFamilyNegentropy A hA (coordBoolFamily (Fin n)) {i} = 0)
    (pairs : Finset (Finset (Fin n)))
    (hpairs_mem : ∀ S ∈ pairs, S ∈ irreducibleSubfamilies A hA (coordBoolFamily (Fin n)) 2 η)
    (hJ2_zero : ∀ i j : Fin n, i < j → ({i, j} : Finset (Fin n)) ∉ pairs →
      subsetFamilyNegentropy A hA (coordBoolFamily (Fin n)) {i, j} = 0) :
    irreducibleSubfamilies A hA (coordBoolFamily (Fin n)) 2 η = pairs := by
  ext S; refine ⟨fun hS ↦ ?_, fun hS ↦ hpairs_mem S hS⟩
  rw [mem_irreducibleSubfamilies_iff] at hS
  rcases (by have := hS.2.nonempty.card_pos; omega : #S = 1 ∨ #S = 2) with h1 | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    have hSirr := hS.2; rw [isIrreducibleSubfamily_singleton_iff, hJ1] at hSirr; linarith
  · by_contra hnot; obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · exact not_isIrreducibleSubfamily_pair_of_zero A hA hη hij (hJ1 i) (hJ1 j)
        (hJ2_zero i j hij_lt hnot) hS.2
    · rw [Finset.pair_comm] at hnot
      exact not_isIrreducibleSubfamily_pair_of_zero A hA hη hji_lt.ne (hJ1 j) (hJ1 i)
        (hJ2_zero j i hji_lt hnot) (by simpa only [Finset.pair_comm] using hS.2)

/-- Counterexample showing that `2 * k * η < J_A(T \ I | I)` can occur when `#(T \ I) + #I > k`:
on `Fin 5 → Bool` with `k = 2`, `A = {x | x 3 = x 0 ∧ x 4 = x 1 ∧ x 2 = xor (x 0) (x 1)}`,
`F = coordBoolFamily (Fin 5)`, and `T = {2}`, for every `0 < η < Real.log 2 / 4`, we have
`subsetDensity A = 1 / 8`, `I = {0, 1, 3, 4}`, `T \ I = {2}`, `#(T \ I) + #I = 5 > 2`, and
`2 * 2 * η < J_A(T \ I | I) = Real.log 2`. -/
theorem exists_irreducibleSupport_condNegentropy_gt {η : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < Real.log 2 / 4) :
    let A : Finset (Fin 5 → Bool) :=
      Finset.univ.filter fun x ↦ x 3 = x 0 ∧ x 4 = x 1 ∧ x 2 = xor (x 0) (x 1)
    let F := coordBoolFamily (Fin 5)
    let T : Finset (Fin 5) := {2}
    ∃ hA : A.Nonempty, subsetDensity A = 1 / 8 ∧
      let I := irreducibleSupport A hA F 2 η
      I = ({0, 1, 3, 4} : Finset (Fin 5)) ∧ T \ I = ({2} : Finset (Fin 5)) ∧
      #(T \ I) + #I = 5 ∧ 2 < #(T \ I) + #I ∧
      subsetFamilyCondNegentropy A hA F (T \ I) I = Real.log 2 ∧
      2 * (2 : ℝ) * η < subsetFamilyCondNegentropy A hA F (T \ I) I := by
  intro A F T
  have hA : A.Nonempty := ⟨fun _ ↦ false, by decide⟩; have hcardA : #A = 4 := by decide
  have hunif : ∀ i : Fin 5, (subsetUniformPMF A hA).map (fun x ↦ x i) = PMF.uniformFintype Bool :=
    fun i ↦ subsetUniformPMF_map_coord_eq_uniform A hA hcardA i
      fun b ↦ by fin_cases i <;> cases b <;> decide
  have hJ1 : ∀ i : Fin 5, subsetFamilyNegentropy A hA F {i} = 0 := fun i ↦ by
    rw [subsetFamilyNegentropy_singleton, subsetNegentropy_eq_zero_iff]; exact hunif i
  have hJ03 := subsetFamilyNegentropy_pair_const_eq_log_two A hA (by decide : (0 : Fin 5) ≠ 3)
    (fun x hx ↦ (Finset.mem_filter.mp hx).2.1.symm) (hunif 0)
  have hJ14 := subsetFamilyNegentropy_pair_const_eq_log_two A hA (by decide : (1 : Fin 5) ≠ 4)
    (fun x hx ↦ (Finset.mem_filter.mp hx).2.2.1.symm) (hunif 1)
  have hinj_pair : ∀ (i j : Fin 5), i < j →
      ({i, j} : Finset (Fin 5)) ∉ ({{0, 3}, {1, 4}} : Finset (Finset (Fin 5))) →
      Set.InjOn (fun x : Fin 5 → Bool ↦ (x i, x j)) (A : Set (Fin 5 → Bool)) := by
    intro i j hij hnot x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A] at hx hy
    have h01 : x 0 = y 0 ∧ x 1 = y 1 := by
      have hx' := hx; have hy' := hy; have hpi := Prod.mk.inj hxy
      fin_cases i <;> fin_cases j <;> simp_all
    ext k; fin_cases k <;> simp_all
  have hsub_eq : irreducibleSubfamilies A hA F 2 η = {{0, 3}, {1, 4}} :=
    irreducibleSubfamilies_two_eq_of_singletons_zero A hA hη_pos hJ1 {{0, 3}, {1, 4}}
      (fun S hS ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl
        · exact mem_irreducibleSubfamilies_pair_of_single_zero A hA le_rfl η (by decide)
            (hJ1 0) (hJ1 3) (by rw [hJ03]; linarith)
        · exact mem_irreducibleSubfamilies_pair_of_single_zero A hA le_rfl η (by decide)
            (hJ1 1) (hJ1 4) (by rw [hJ14]; linarith))
      fun i j hij hnot ↦
        subsetFamilyNegentropy_pair_zero_of_injOn A hA hcardA hij.ne (hinj_pair i j hij hnot)
  have hI_eq : irreducibleSupport A hA F 2 η = ({0, 1, 3, 4} : Finset (Fin 5)) := by
    ext a; rw [mem_irreducibleSupport_iff, hsub_eq]; fin_cases a <;> decide
  have hcond_eq : subsetFamilyCondNegentropy A hA F (T \ irreducibleSupport A hA F 2 η)
      (irreducibleSupport A hA F 2 η) = Real.log 2 := by
    rw [hI_eq, show T \ ({0, 1, 3, 4} : Finset (Fin 5)) = {2} by decide,
      subsetFamilyCondNegentropy_eq_sub A hA F (by decide),
      show ({2} : Finset (Fin 5)) ∪ {0, 1, 3, 4} = Finset.univ by decide]
    let e₅ : (∀ _a : (Finset.univ : Finset (Fin 5)), Bool) ≃ (Fin 5 → Bool) :=
      { toFun := fun g i ↦ g ⟨i, Finset.mem_univ i⟩, invFun := fun x a ↦ x a.1,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hJ5 : subsetFamilyNegentropy A hA F Finset.univ = 3 * Real.log 2 := by
      rw [subsetFamilyNegentropy_eq_subsetNegentropy, ← subsetNegentropy_comp_equiv _ _ _ e₅,
        show (e₅ ∘ fun x (a : (Finset.univ : Finset (Fin 5))) ↦ F a.1 x) = id by funext x i; rfl,
        subsetNegentropy_eq_log_card_sub, subsetEntropy_of_injOn _ _ id (fun _ _ _ _ h ↦ h),
        hcardA, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        show ((2 ^ 5 : ℕ) : ℝ) = 2 ^ 5 by norm_num, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow, Real.log_pow]; ring
    let e₄ : (∀ _a : ({0, 1, 3, 4} : Finset (Fin 5)), Bool) ≃ (Fin 4 → Bool) :=
      { toFun := fun g i ↦ match i with
          | 0 => g ⟨0, by decide⟩ | 1 => g ⟨1, by decide⟩
          | 2 => g ⟨3, by decide⟩ | 3 => g ⟨4, by decide⟩
        invFun := fun x a ↦ match ha : a.1 with
          | 0 => x 0 | 1 => x 1 | 3 => x 2 | 4 => x 3
          | 2 => False.elim (by have hm := a.2; rw [ha] at hm; simp at hm)
        left_inv := fun g ↦ by ext ⟨a, ha⟩; fin_cases a <;> simp at ha ⊢
        right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
    have hinj4 : Set.InjOn (e₄ ∘ fun x (a : ({0, 1, 3, 4} : Finset (Fin 5))) ↦ F a.1 x)
        (A : Set (Fin 5 → Bool)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A] at hx hy
      have h0 : x 0 = y 0 := congrFun hxy 0; have h1 : x 1 = y 1 := congrFun hxy 1
      ext k; fin_cases k <;> simp_all
    have hJ4 : subsetFamilyNegentropy A hA F ({0, 1, 3, 4} : Finset (Fin 5)) = 2 * Real.log 2 := by
      rw [subsetFamilyNegentropy_eq_subsetNegentropy, ← subsetNegentropy_comp_equiv _ _ _ e₄,
        subsetNegentropy_eq_log_card_sub, subsetEntropy_of_injOn _ _ _ hinj4, hcardA,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        show ((2 ^ 4 : ℕ) : ℝ) = 2 ^ 4 by norm_num, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow, Real.log_pow]; ring
    rw [hJ5, hJ4]; ring
  refine ⟨hA, ?_, hI_eq, ?_, ?_, ?_, hcond_eq, ?_⟩ <;>
    first
    | (rw [subsetDensity_def, hcardA, Fintype.card_fin]; norm_num)
    | (rw [hI_eq]; decide)
    | (rw [hcond_eq]; linarith)

end ErratumWitness

/-! ### 3. Close Distributions for Forms with Bounded Support -/

section BoundedIrreducibleSubfamilies

private lemma sum_choose_le_two_mul_choose {F m : ℕ} (hF : 3 * m ≤ F) :
    ∑ t ∈ Finset.range (m + 1), F.choose t ≤ 2 * F.choose m := by
  have hstep : ∀ j, j < m → 2 * F.choose j ≤ F.choose (j + 1) := fun j hj ↦ by
    have hrec : (j + 1) * F.choose (j + 1) = F.choose j * (F - j) := by
      have h1 := (Nat.descFactorial_eq_factorial_mul_choose F (j + 1)).symm
      rw [Nat.descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.factorial_succ] at h1
      have hfact := Nat.factorial_pos j; nlinarith
    have h2 : 2 * (j + 1) ≤ F - j := by omega
    exact Nat.le_of_mul_le_mul_left (by nlinarith) (Nat.succ_pos j)
  have hind : ∀ j, j ≤ m → ∑ t ∈ Finset.range (j + 1), F.choose t ≤ 2 * F.choose j := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; rw [Finset.sum_range_succ]
      have h1 := ih (Nat.le_of_succ_le hj); have h2 := hstep j (Nat.lt_of_succ_le hj); omega
  exact hind m le_rfl

private lemma card_finset_card_le_le_sum_choose (κ : Type*) [Fintype κ] (m : ℕ) :
    #((Finset.univ : Finset (Finset κ)).filter fun J ↦ #J ≤ m) ≤
      ∑ t ∈ Finset.range (m + 1), (Fintype.card κ).choose t := by
  classical
  have hsub : ((Finset.univ : Finset (Finset κ)).filter fun J ↦ #J ≤ m) ⊆
      (Finset.range (m + 1)).biUnion fun t ↦ (Finset.univ : Finset κ).powersetCard t :=
    fun J hJ ↦ Finset.mem_biUnion.mpr ⟨#J, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.mem_filter.mp hJ).2), Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, rfl⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum
    fun t _ ↦ by rw [Finset.card_powersetCard, Finset.card_univ]))

private lemma exists_fiber_card_ge {α β : Type*} [DecidableEq β]
    (L : Finset α) (S : Finset β) (hS : S.Nonempty) (g : α → β) (hg : ∀ i ∈ L, g i ∈ S) :
    ∃ b ∈ S, #L ≤ #S * #(L.filter fun i ↦ g i = b) := by
  by_contra! hlt
  have hstrict := Finset.sum_lt_sum_of_nonempty hS hlt
  rw [← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise hg,
    Finset.sum_const, smul_eq_mul] at hstrict
  exact lt_irrefl _ hstrict

/-- For any `1 ≤ k` and `1 ≤ K`, there exists `N ≥ 1` depending only on `k` and `K` such that for
every codomain bound `1 ≤ D₀`, any family of functions `f : ∀ a : κ, (ι → Bool) → D a` with
`N ≤ |κ|` and `|D a| ≤ D₀`, any `η ∈ (0, 1)`, and any finite family of nonempty cube subsets `A i`
each having at most `K` irreducible subfamilies of size at most `k`, there is a subfamily
`L' ⊆ L` on which every `k`-ary composition `x ↦ G (fun j ↦ f (g j) x)` has distribution diameter
at most `10 * D₀ ^ k * √k * η ^ (1 / 4)`. -/
theorem exists_subfamily_diam_le_of_card_irreducibleSubfamilies_le
    {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K) :
    ∃ N ≥ 1, ∀ {D₀ : ℕ}, 1 ≤ D₀ →
      ∀ {ι κ κ' : Type*} [Fintype ι] [Fintype κ] {D : κ → Type*} [∀ a, Fintype (D a)]
        (f : ∀ a : κ, (ι → Bool) → D a), (∀ a, Fintype.card (D a) ≤ D₀) →
        N ≤ Fintype.card κ → ∀ {η : ℝ}, η ∈ Set.Ioo 0 1 →
        ∀ (L : Finset κ') (A : κ' → Finset (ι → Bool)) (hA : ∀ i ∈ L, (A i).Nonempty),
        (∀ i (hi : i ∈ L), #(irreducibleSubfamilies (A i) (hA i hi) f k η) ≤ K) →
        ∃ (L' : Finset κ') (hL' : L' ⊆ L),
          ((η / ((K * k : ℕ) : ℝ)) ^ (D₀ ^ (K * k)) /
            (2 * ((Fintype.card κ).choose (k * K) : ℝ))) * (#L : ℝ) ≤ (#L' : ℝ) ∧
          ∀ {D' : Type*} [Fintype D'] (g : Fin k → κ) (G : (∀ j : Fin k, D (g j)) → D'),
            subsetFamilyDiam L' A (fun i hi ↦ hA i (hL' hi)) (fun x ↦ G fun j ↦ f (g j) x) ≤
              10 * (D₀ : ℝ) ^ k * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) := by
  refine ⟨3 * (k * K), by nlinarith,
    fun {D₀} hD₀ {ι κ κ'} _ _ {D} _ f hcard hN {η} hη L A hA hirr ↦ ?_⟩
  classical
  have hη_pos : 0 < η := hη.1
  have hk_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have hD₀_ge1 : (1 : ℝ) ≤ (D₀ : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hD₀)
  rcases L.eq_empty_or_nonempty with rfl | _
  · refine ⟨∅, Finset.Subset.rfl, by simp, fun {D'} _ g G ↦ ?_⟩
    rw [subsetFamilyDiam_eq_pmfFamilyDiam, Finset.attach_empty, pmfFamilyDiam_empty]; positivity
  set m : ℕ := k * K; have hm_pos : 1 ≤ m := Nat.mul_pos hk hK
  have hm_comm : K * k = m := Nat.mul_comm K k
  set 𝒮 : Finset (Finset κ) := (Finset.univ : Finset (Finset κ)).filter fun J ↦ #J ≤ m
  let I_map : κ' → Finset κ :=
    fun i ↦ if hi : i ∈ L then irreducibleSupport (A i) (hA i hi) f k η else ∅
  have hI_mem : ∀ i ∈ L, I_map i ∈ 𝒮 := fun i hi ↦ by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    simp only [I_map, dite_eq_left hi]
    exact (card_irreducibleSupport_le (A i) (hA i hi) f k η).trans
      (Nat.mul_le_mul_left k (hirr i hi))
  obtain ⟨I, hI_mem_𝒮, hI_card⟩ := exists_fiber_card_ge L 𝒮
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ I_map hI_mem
  have hI_le : #I ≤ m := (Finset.mem_filter.mp hI_mem_𝒮).2
  let L₁ : Finset κ' := L.filter fun i ↦ I_map i = I
  have hL₁_sub : L₁ ⊆ L := Finset.filter_subset _ _
  have h𝒮_le : #𝒮 ≤ 2 * (Fintype.card κ).choose m :=
    (card_finset_card_le_le_sum_choose κ m).trans (sum_choose_le_two_mul_choose hN)
  have hchoose_pos : (0 : ℝ) < ((Fintype.card κ).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ Fintype.card κ)
  have hL₁_ge : (#L : ℝ) / (2 * ((Fintype.card κ).choose m : ℝ)) ≤ (#L₁ : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (hI_card.trans (Nat.mul_le_mul_right _ h𝒮_le)).trans_eq (by ring)
  have hL₁_I : ∀ i (hi : i ∈ L₁),
      irreducibleSupport (A i) (hA i (hL₁_sub hi)) f k η = I := fun i hi ↦ by
    have hmem := Finset.mem_filter.mp hi; simpa [I_map, dite_eq_left hmem.1] using hmem.2
  by_cases hη625 : η < 1 / 625
  · have hcard_I_nat : Fintype.card (∀ a : I, D a.1) ≤ D₀ ^ (K * k) := by
      rw [Fintype.card_pi]
      exact (Finset.prod_le_prod fun a _ ↦ hcard a.1).trans
        (by simpa using Nat.pow_le_pow_right hD₀ (hm_comm ▸ hI_le))
    obtain ⟨L', hL'_sub, hL'_card, hL'_diam⟩ := exists_subfamily_subsetFamilyDiam_le_of_lt_inv_625
      hcard_I_nat (B_base := K * k) (hm_comm ▸ hm_pos) hη_pos hη625 L₁ A
      (fun i hi ↦ hA i (hL₁_sub hi)) (fun x (a : I) ↦ f a.1 x)
    refine ⟨L', hL'_sub.trans hL₁_sub, ?_, fun {D'} _ g G ↦ ?_⟩
    · calc ((η / ((K * k : ℕ) : ℝ)) ^ (D₀ ^ (K * k)) /
              (2 * ((Fintype.card κ).choose m : ℝ))) * (#L : ℝ)
          = (η / ((K * k : ℕ) : ℝ)) ^ (D₀ ^ (K * k)) *
              ((#L : ℝ) / (2 * ((Fintype.card κ).choose m : ℝ))) := by ring
        _ ≤ (η / ((K * k : ℕ) : ℝ)) ^ (D₀ ^ (K * k)) * (#L₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hL₁_ge (by positivity)
        _ ≤ (#L' : ℝ) := hL'_card
    · let T : Finset κ := Finset.univ.image g
      have hTk : #T ≤ k := Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
      let H : (∀ a : T, D a.1) → D' :=
        fun y ↦ G fun j ↦ y ⟨g j, Finset.mem_image_of_mem g (Finset.mem_univ j)⟩
      rw [show (fun x ↦ G fun j ↦ f (g j) x) = H ∘ (fun x (a : T) ↦ f a.1 x) from rfl]
      refine (subsetFamilyDiam_comp_le L' A _ _ H).trans ?_
      rw [subsetFamilyDiam_le_iff (by positivity)]; intro i hi j hj
      have hIi := hL₁_I i (hL'_sub hi); have hIj := hL₁_I j (hL'_sub hj)
      have hTV_I : subsetTV (A i) (hA i (hL₁_sub (hL'_sub hi))) (A j)
          (hA j (hL₁_sub (hL'_sub hj))) (fun x (a : irreducibleSupport (A i)
            (hA i (hL₁_sub (hL'_sub hi))) f k η) ↦ f a.1 x) ≤ 18 * η := by
        rw [subsetTV_restrict_congr _ _ _ _ f hIi]
        exact (subsetTV_le_subsetFamilyDiam hi hj).trans hL'_diam
      exact subsetTV_le_of_eq_irreducibleSupport_of_le_eighteen_mul hk hD₀ hη_pos f hcard
        _ _ _ _ (hIi.trans hIj.symm) hTV_I hTk
  · push Not at hη625
    refine ⟨L₁, hL₁_sub, ?_, fun {D'} _ g G ↦ ?_⟩
    · have hKm_ge1 : (1 : ℝ) ≤ ((K * k : ℕ) : ℝ) := by exact_mod_cast (hm_comm ▸ hm_pos)
      have hpow_le1 : (η / ((K * k : ℕ) : ℝ)) ^ (D₀ ^ (K * k)) ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (hη.2.le.trans hKm_ge1))
      calc ((η / ((K * k : ℕ) : ℝ)) ^ (D₀ ^ (K * k)) /
              (2 * ((Fintype.card κ).choose m : ℝ))) * (#L : ℝ)
          ≤ (1 / (2 * ((Fintype.card κ).choose m : ℝ))) * (#L : ℝ) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le1 (by positivity))
                (Nat.cast_nonneg _)
        _ = (#L : ℝ) / (2 * ((Fintype.card κ).choose m : ℝ)) := by ring
        _ ≤ (#L₁ : ℝ) := hL₁_ge
    · have hdiam2 : subsetFamilyDiam L₁ A (fun i hi ↦ hA i (hL₁_sub hi))
          (fun x ↦ G fun j ↦ f (g j) x) ≤ 2 := by
        rw [subsetFamilyDiam_eq_pmfFamilyDiam]; exact pmfFamilyDiam_le_two _ _
      have hfifth_le : (1 / 5 : ℝ) ≤ η ^ ((1 : ℝ) / 4) := by
        have h1 : ((1 / 5 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) ≤ η ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) (by norm_num at *; exact hη625) (by positivity)
        rwa [← Real.rpow_mul (by norm_num),
          show (4 : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h1
      have h1 : 1 ≤ (D₀ : ℝ) ^ k * Real.sqrt (k : ℝ) :=
        one_le_mul_of_one_le_of_one_le hD₀_ge1 hk_ge1
      exact hdiam2.trans (by nlinarith)

end BoundedIrreducibleSubfamilies

/-! ### 4. Close Distributions for Functions Depending on Boundedly Many Coordinates -/

section BoundedCoordinateFunctions

private def emptyCod : Empty → Type := Empty.elim
private instance instFintypeEmptyCod (a : Empty) : Fintype (emptyCod a) := a.elim
private def emptyExt {ι : Type*} : ∀ a : Empty, (ι → Bool) → emptyCod a := fun a ↦ a.elim

private lemma subsetFamilyNegentropy_coordBoolFamily_eq_coordPlusExt {ι : Type*}
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (S : Finset ι) :
    subsetFamilyNegentropy A hA (coordBoolFamily ι) S =
      subsetFamilyNegentropy A hA (coordPlusExtFamily (emptyExt (ι := ι)))
        (S.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  classical
  let e : ι ↪ ι ⊕ Empty := ⟨Sum.inl, Sum.inl_injective⟩
  let eqv : (∀ b : ↥(S.map e), coordPlusExtCod ι emptyCod b.1) ≃ (∀ _a : S, Bool) :=
    { toFun := fun u a ↦ (u ⟨Sum.inl a.1, Finset.mem_map_of_mem e a.2⟩).down
      invFun := fun v b ↦ by
        rcases b with ⟨j | emp, hx⟩
        · exact ULift.up (v ⟨j, by simpa [e] using hx⟩)
        · exact emp.elim
      left_inv := fun u ↦ by
        ext ⟨x, _⟩; rcases x with j | emp
        · rfl
        · exact emp.elim
      right_inv := fun _ ↦ rfl }
  rw [subsetFamilyNegentropy_eq_subsetNegentropy, subsetFamilyNegentropy_eq_subsetNegentropy,
    ← subsetNegentropy_comp_equiv A hA _ eqv,
    show (eqv ∘ fun x (b : ↥(S.map e)) ↦ coordPlusExtFamily (emptyExt (ι := ι)) b.1 x) =
      fun x (a : S) ↦ coordBoolFamily ι a.1 x from rfl]

private lemma card_irreducibleSubfamilies_coordBoolFamily_le {ι : Type*} [Fintype ι]
    {A : Finset (ι → Bool)} (hA : A.Nonempty) {k : ℕ} (hk : 1 ≤ k) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hAδ : δ ≤ subsetDensity A) :
    (#(irreducibleSubfamilies A hA (coordBoolFamily ι) k η) : ℝ) ≤
      ((k + 1).factorial : ℝ) * (η⁻¹ * Real.log (2 * δ⁻¹)) ^ k := by
  classical
  let e : ι ↪ ι ⊕ Empty := ⟨Sum.inl, Sum.inl_injective⟩
  have hcard_le : #(irreducibleSubfamilies A hA (coordBoolFamily ι) k η) ≤
      #(irreducibleSubfamilies A hA (coordPlusExtFamily (emptyExt (ι := ι))) k η) := by
    refine Finset.card_le_card_of_injOn (fun S ↦ S.map e) (fun S hS ↦ ?_)
      fun S₁ _ S₂ _ h ↦ Finset.map_injective e h
    rw [Finset.mem_coe, mem_irreducibleSubfamilies_iff] at hS ⊢
    refine ⟨(Finset.card_map e).symm ▸ hS.1, ?_⟩
    rw [isIrreducibleSubfamily_iff] at hS ⊢
    rcases hS.2 with ⟨hSne, ⟨a, rfl, hηS⟩ | ⟨h1S, hall⟩⟩
    · refine ⟨Finset.Nonempty.map (f := e) hSne, Or.inl ⟨Sum.inl a, Finset.map_singleton e a, ?_⟩⟩
      rwa [← subsetFamilyNegentropy_coordBoolFamily_eq_coordPlusExt]
    · refine ⟨Finset.Nonempty.map (f := e) hSne,
        Or.inr ⟨(Finset.card_map e).symm ▸ h1S, fun t P' ht hP'ne hP'dj hP'U ↦ ?_⟩⟩
      let P : Fin t → Finset ι :=
        fun i ↦ (P' i).preimage e (Set.injOn_of_injective Sum.inl_injective)
      have hP_map : ∀ i : Fin t, (P i).map e = P' i := fun i ↦ by
        ext x; rcases x with j | emp
        · simp [P, e]
        · have hsub := hP'U ▸ Finset.subset_biUnion_of_mem P' (Finset.mem_univ i)
          have h1 : Sum.inr emp ∉ P' i := fun hmem ↦ by have hmem' := hsub hmem; simp [e] at hmem'
          simp [h1, e]
      have hPne : ∀ i : Fin t, (P i).Nonempty := fun i ↦ by
        obtain ⟨x, hx⟩ := hP'ne i; rw [← hP_map i, Finset.mem_map] at hx
        exact ⟨hx.choose, hx.choose_spec.1⟩
      have hPdj : Pairwise fun i j ↦ Disjoint (P i) (P j) := fun i j hij ↦ by
        dsimp only; rw [← Finset.disjoint_map e, hP_map i, hP_map j]; exact hP'dj hij
      have hPU : Finset.univ.biUnion P = S := by
        ext j; dsimp only at hP'U; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        rw [← Finset.mem_map' e, ← hP'U, Finset.mem_biUnion]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hP_map i ▸ Finset.mem_map_of_mem e hi⟩,
          fun ⟨i, _, hi⟩ ↦ ⟨i, by rwa [← hP_map i, Finset.mem_map'] at hi⟩⟩
      have hineq := hall t P ht hPne hPdj hPU
      rw [← subsetFamilyNegentropy_coordBoolFamily_eq_coordPlusExt A hA S]
      have hsum_eq : ∑ i : Fin t, subsetFamilyNegentropy A hA
            (coordPlusExtFamily (emptyExt (ι := ι))) (P' i) =
          ∑ i : Fin t, subsetFamilyNegentropy A hA (coordBoolFamily ι) (P i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← hP_map i, ← subsetFamilyNegentropy_coordBoolFamily_eq_coordPlusExt]
      rwa [hsum_eq]
  have hbound :=
    card_irreducibleSubfamilies_coordPlusExtFamily_le (emptyExt (ι := ι)) hA hk hδ hη hAδ
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hbound
  have hlog_nn : 0 ≤ Real.log δ⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ hδ).mpr (hAδ.trans (subsetDensity_le_one A)))
  have hlog_le : Real.log δ⁻¹ ≤ Real.log (2 * δ⁻¹) :=
    Real.log_le_log (inv_pos.mpr hδ) (by linarith [inv_pos.mpr hδ])
  have hpow_le : (η⁻¹ * Real.log δ⁻¹) ^ k ≤ (η⁻¹ * Real.log (2 * δ⁻¹)) ^ k :=
    pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hη.le) hlog_nn)
      (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hη.le)) k
  exact (by exact_mod_cast hcard_le :
      (#(irreducibleSubfamilies A hA (coordBoolFamily ι) k η) : ℝ) ≤ _).trans
    (hbound.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)))

private lemma exists_nat_pow_ge_inv (x : ℝ) : ∃ m : ℕ, x⁻¹ ≤ (2 : ℝ) ^ m := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt x⁻¹ (by norm_num : (1 : ℝ) < 2); exact ⟨m, hm.le⟩

/-- All-dimension formulation of bounded-coordinate distribution proximity: for any `δ > 0`,
`k ≥ 1`, and `ν > 0`, there exists `c > 0` depending only on `δ`, `k`, and `ν` such that for every
`n : ℕ` and `s : ℕ`, given `s` nonempty subsets `A i ⊆ (Fin n → Bool)` each of density at least
`δ`, there is a subfamily `S` of size at least `s / (n + 1) ^ c` on which every function
`g : (Fin n → Bool) → D` depending on at most `k` coordinates has distribution diameter at most
`ν`. -/
theorem exists_subfamily_diam_le_of_depends_on_le_all_dim.{u}
    {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) {ν : ℝ} (hν : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n s : ℕ) (A : Fin s → Finset (Fin n → Bool)) (hA : ∀ i : Fin s, (A i).Nonempty),
      (∀ i : Fin s, δ ≤ subsetDensity (A i)) →
      ∃ S : Finset (Fin s), (s : ℝ) / ((n : ℝ) + 1) ^ c ≤ (#S : ℝ) ∧
        ∀ {D : Type u} [Fintype D] (g : (Fin n → Bool) → D),
          (∃ T : Finset (Fin n), #T ≤ k ∧ ∀ x y, (∀ j ∈ T, x j = y j) → g x = g y) →
          subsetFamilyDiam S A (fun i _ ↦ hA i) g ≤ ν := by
  have hfin0 : ∀ (c : ℝ) (s : ℕ) (A : Fin s → Finset (Fin 0 → Bool))
      (hA : ∀ i : Fin s, (A i).Nonempty),
      ∃ S : Finset (Fin s), (s : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ c ≤ (#S : ℝ) ∧
        ∀ {D : Type u} [Fintype D] (g : (Fin 0 → Bool) → D),
          (∃ T : Finset (Fin 0), #T ≤ k ∧ ∀ x y, (∀ j ∈ T, x j = y j) → g x = g y) →
          subsetFamilyDiam S A (fun i _ ↦ hA i) g ≤ ν := by
    intro c s A hA
    have huniv : ∀ i : Fin s, A i = Finset.univ := fun i ↦ by
      obtain ⟨x₀, hx₀⟩ := hA i
      ext x; simp only [Finset.mem_univ, iff_true]
      exact (funext fun j ↦ Fin.elim0 j : x = x₀) ▸ hx₀
    refine ⟨Finset.univ, by simp, fun {D} _ g _ ↦ ?_⟩
    rw [subsetFamilyDiam_le_iff hν.le]
    intro i _ j _
    have hpmf : ∀ {S₁ S₂ : Finset (Fin 0 → Bool)}, S₁ = S₂ →
        ∀ (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
        subsetPushPMF S₁ h₁ g = subsetPushPMF S₂ h₂ g := by
      intro S₁ S₂ h _ _; subst h; rfl
    rw [subsetTV_def, hpmf ((huniv i).trans (huniv j).symm) (hA i) (hA j), pmfTV_self]
    exact hν.le
  by_cases hδ1 : δ ≤ 1
  · let M : ℝ := 10 * (2 : ℝ) ^ k * Real.sqrt (k : ℝ); have hM_pos : 0 < M := by positivity
    let t : ℝ := min (1 / 2) (ν / M)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hν hM_pos)
    let η : ℝ := t ^ 4; have hη_pos : 0 < η := pow_pos ht_pos 4
    have hη_lt1 : η < 1 := by
      have h1 : t ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ ht_pos.le (min_le_left _ _) 4; linarith
    have hη_nu : 10 * (2 : ℝ) ^ k * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) ≤ ν := by
      have hq : η ^ ((1 : ℝ) / 4) = t := by
        dsimp only [η]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
      rw [hq]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq
        (mul_div_cancel₀ _ hM_pos.ne')
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (((k + 1).factorial : ℝ) * (η⁻¹ * Real.log (2 * δ⁻¹)) ^ k)
    let K : ℕ := max K₀ 1; have hK : 1 ≤ K := le_max_right _ _
    have hK_ge : ((k + 1).factorial : ℝ) * (η⁻¹ * Real.log (2 * δ⁻¹)) ^ k ≤ (K : ℝ) :=
      hK₀.le.trans (by exact_mod_cast le_max_left K₀ 1)
    obtain ⟨N₁, _, hprop32⟩ := exists_subfamily_diam_le_of_card_irreducibleSubfamilies_le
      (k := k) (K := K) hk hK
    let m : ℕ := k * K; let N₁' : ℕ := max N₁ m
    let α : ℝ := (η / ((K * k : ℕ) : ℝ)) ^ (2 ^ (K * k)); have hα_pos : 0 < α := by positivity
    obtain ⟨k₁, hk₁⟩ := exists_nat_pow_ge_inv α
    obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := exists_subfamily_subsetFamilyDiam_le.{0, 0, 0} (2 ^ N₁') hν
    obtain ⟨k₂, hk₂⟩ := exists_nat_pow_ge_inv c₀
    let C : ℕ := max (k₁ + m + 1) k₂
    refine ⟨(C : ℝ), Nat.cast_pos.mpr (le_trans (by omega : 1 ≤ k₁ + m + 1) (le_max_left _ _)),
      fun n s A hA hdens ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hfin0 (C : ℝ) s A hA
    rcases Nat.eq_zero_or_pos s with rfl | _
    · refine ⟨∅, by simp, fun {D} _ g _ ↦ ?_⟩
      rw [subsetFamilyDiam_eq_pmfFamilyDiam, Finset.attach_empty, pmfFamilyDiam_empty]; exact hν.le
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    by_cases hN₁'_le : N₁' ≤ n
    · have hN₁_le : N₁ ≤ n := (le_max_left _ _).trans hN₁'_le
      have hm_le : m ≤ n := (le_max_right _ _).trans hN₁'_le
      have hirr_le : ∀ i (_hi : i ∈ (Finset.univ : Finset (Fin s))),
          #(irreducibleSubfamilies (A i) (hA i) (coordBoolFamily (Fin n)) k η) ≤ K := fun i _ ↦ by
        exact_mod_cast (card_irreducibleSubfamilies_coordBoolFamily_le (hA i) hk hδ hη_pos
          (hdens i)).trans hK_ge
      obtain ⟨S, _, hS_card, hS_diam⟩ := hprop32 (D₀ := 2) (by norm_num)
        (coordBoolFamily (Fin n)) (fun _ ↦ by simp)
        (by simpa [Fintype.card_fin] using hN₁_le) ⟨hη_pos, hη_lt1⟩
        (Finset.univ : Finset (Fin s)) A (fun i _ ↦ hA i) hirr_le
      have hchoose_le : ((n.choose m : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ m := by
        have hnat : n.choose m ≤ n ^ m := by
          have h1 := (Nat.descFactorial_eq_factorial_mul_choose n m).symm
          have h2 := Nat.descFactorial_le_pow n m; have h3 := Nat.factorial_pos m; nlinarith
        exact (by exact_mod_cast hnat : ((n.choose m : ℕ) : ℝ) ≤ (n : ℝ) ^ m).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) m)
      have hpow_k₁ : 1 / ((n : ℝ) + 1) ^ k₁ ≤ α := by
        rw [one_div]
        exact inv_le_of_inv_le₀ hα_pos (hk₁.trans (pow_le_pow_left₀ (by norm_num) hn2 k₁))
      have hpow_m1 : 1 / ((n : ℝ) + 1) ^ (m + 1) ≤ 1 / (2 * (n.choose m : ℝ)) := by
        have hchoose_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm_le
        exact one_div_le_one_div_of_le (by positivity)
          (by rw [pow_succ']; exact mul_le_mul hn2 hchoose_le (by positivity) (by positivity))
      have hcoef :
          1 / ((n : ℝ) + 1) ^ (C : ℝ) ≤ α / (2 * ((Fintype.card (Fin n)).choose m : ℝ)) := by
        rw [Real.rpow_natCast, Fintype.card_fin]
        calc 1 / ((n : ℝ) + 1) ^ C
            ≤ 1 / ((n : ℝ) + 1) ^ (k₁ + m + 1) := one_div_le_one_div_of_le (pow_pos hn1_pos _)
                (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
          _ = (1 / ((n : ℝ) + 1) ^ k₁) * (1 / ((n : ℝ) + 1) ^ (m + 1)) := by
              rw [one_div, one_div, one_div, ← mul_inv, add_assoc, pow_add]
          _ ≤ α * (1 / (2 * (n.choose m : ℝ))) :=
              mul_le_mul hpow_k₁ hpow_m1 (by positivity) hα_pos.le
          _ = α / (2 * (n.choose m : ℝ)) := by ring
      refine ⟨S, ?_, fun {D} _ g ⟨T, hTk, hgT⟩ ↦ ?_⟩
      · have hS_card' : (α / (2 * ((Fintype.card (Fin n)).choose m : ℝ))) * (s : ℝ) ≤ (#S : ℝ) := by
          simpa [m, α, Finset.card_univ, Fintype.card_fin] using hS_card
        calc (s : ℝ) / ((n : ℝ) + 1) ^ (C : ℝ) = (1 / ((n : ℝ) + 1) ^ (C : ℝ)) * (s : ℝ) := by ring
          _ ≤ (α / (2 * ((Fintype.card (Fin n)).choose m : ℝ))) * (s : ℝ) :=
              mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg s)
          _ ≤ (#S : ℝ) := hS_card'
      · rcases T.eq_empty_or_nonempty with rfl | hTne
        · let u : Fin k → Fin n := fun _ ↦ ⟨0, by omega⟩
          let G : (∀ _ : Fin k, Bool) → D := fun _ ↦ g (fun _ ↦ false)
          rw [show g = fun x ↦ G fun j ↦ coordBoolFamily (Fin n) (u j) x from funext fun x ↦
            hgT x (fun _ ↦ false) fun j hj ↦ False.elim (Finset.notMem_empty j hj)]
          exact (hS_diam u G).trans hη_nu
        · obtain ⟨t₀, _⟩ := hTne; let eT : Fin (#T) ≃ T := T.equivFin.symm
          let u : Fin k → Fin n := fun j ↦ if hj : j.1 < #T then (eT ⟨j.1, hj⟩).1 else t₀
          let G : (∀ _ : Fin k, Bool) → D := fun v ↦
            g fun i ↦ if hi : ∃ j : Fin k, u j = i then v (Classical.choose hi) else false
          have hcomp : g = fun x ↦ G fun j ↦ coordBoolFamily (Fin n) (u j) x := by
            funext x; refine hgT x _ fun t ht ↦ ?_
            let m₁ := eT.symm ⟨t, ht⟩; let j₀ : Fin k := ⟨m₁.1, Nat.lt_of_lt_of_le m₁.2 hTk⟩
            have hex : ∃ j : Fin k, u j = t := ⟨j₀, by simp [u, dite_eq_left m₁.2, j₀, m₁]⟩
            rw [dite_eq_left hex]; exact congrArg x (Classical.choose_spec hex).symm
          rw [hcomp]; exact (hS_diam u G).trans hη_nu
    · push Not at hN₁'_le
      have hcard_cube : Fintype.card (Fin n → Bool) ≤ 2 ^ N₁' := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact Nat.pow_le_pow_right (by norm_num) hN₁'_le.le
      obtain ⟨S, _, hS_card, hS_diam⟩ :=
        hc₀_bound hcard_cube (Finset.univ : Finset (Fin s)) A (fun i _ ↦ hA i) id
      have hpow_k₂ : 1 / ((n : ℝ) + 1) ^ (C : ℝ) ≤ c₀ := by
        rw [Real.rpow_natCast, one_div]
        exact inv_le_of_inv_le₀ hc₀_pos (hk₂.trans ((pow_le_pow_left₀ (by norm_num) hn2 k₂).trans
          (pow_le_pow_right₀ (by linarith) (le_max_right _ _))))
      refine ⟨S, ?_, fun {D} _ g _ ↦ ?_⟩
      · calc (s : ℝ) / ((n : ℝ) + 1) ^ (C : ℝ) = (1 / ((n : ℝ) + 1) ^ (C : ℝ)) * (s : ℝ) := by ring
          _ ≤ c₀ * (s : ℝ) := mul_le_mul_of_nonneg_right hpow_k₂ (Nat.cast_nonneg s)
          _ ≤ (#S : ℝ) := by simpa [Finset.card_univ, Fintype.card_fin] using hS_card
      · rw [show g = g ∘ id from rfl]; exact (subsetFamilyDiam_comp_le S A _ id g).trans hS_diam
  · refine ⟨1, zero_lt_one, fun n s A hA hdens ↦ ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · refine ⟨∅, by simp, fun {D} _ g _ ↦ ?_⟩
      rw [subsetFamilyDiam_eq_pmfFamilyDiam, Finset.attach_empty, pmfFamilyDiam_empty]; exact hν.le
    · exact absurd ((hdens ⟨0, hs_pos⟩).trans (subsetDensity_le_one (A ⟨0, hs_pos⟩))) hδ1

/-- For any `k ≥ 1` and `ν > 0`, there exists a dimension threshold `N ≥ 1` depending only on `k`
and `ν` such that for every density bound `δ > 0`, there exists `c > 0` depending only on `k`, `ν`,
and `δ` with the following property: for any `n ≥ N` and any `s` nonempty subsets
`A i ⊆ (Fin n → Bool)` of density at least `δ`, there is a subfamily `S` of size at least
`s / (n + 1) ^ c` on which every function `g : (Fin n → Bool) → D` depending on at most `k`
coordinates has distribution diameter at most `ν`. -/
theorem exists_subfamily_diam_le_of_depends_on_le.{u}
    {k : ℕ} (hk : 1 ≤ k) {ν : ℝ} (hν : 0 < ν) :
    ∃ N ≥ 1, ∀ {δ : ℝ}, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), N ≤ n →
      ∀ (s : ℕ) (A : Fin s → Finset (Fin n → Bool)) (hA : ∀ i : Fin s, (A i).Nonempty),
      (∀ i : Fin s, δ ≤ subsetDensity (A i)) →
      ∃ S : Finset (Fin s), (s : ℝ) / ((n : ℝ) + 1) ^ c ≤ (#S : ℝ) ∧
        ∀ {D : Type u} [Fintype D] (g : (Fin n → Bool) → D),
          (∃ T : Finset (Fin n), #T ≤ k ∧ ∀ x y, (∀ j ∈ T, x j = y j) → g x = g y) →
          subsetFamilyDiam S A (fun i _ ↦ hA i) g ≤ ν := by
  refine ⟨1, le_rfl, fun {δ} hδ ↦ ?_⟩
  obtain ⟨c, hc_pos, hall⟩ := exists_subfamily_diam_le_of_depends_on_le_all_dim.{u} hδ hk hν
  exact ⟨c, hc_pos, fun n _ s A hA hdens ↦ hall n s A hA hdens⟩

end BoundedCoordinateFunctions

/-! ### 5. Positive Non-Degenerate Witness on `Fin 4 → Bool` -/

section PositiveWitness

private lemma fin_four_irreducibleSupport_eq_pair {X : Finset (Fin 4 → Bool)} (hX : X.Nonempty)
    (hcardX : #X = 4) (h01 : ∀ x ∈ X, x 0 = x 1)
    (hcount : ∀ (i : Fin 4) (b : Bool), #(X.filter fun x ↦ x i = b) = 2)
    (hinj : ∀ (i j : Fin 4), i < j → (i, j) ≠ (0, 1) →
      Set.InjOn (fun x : Fin 4 → Bool ↦ (x i, x j)) (X : Set (Fin 4 → Bool)))
    {η : ℝ} (hη : η ∈ Set.Ioc 0 (Real.log 2)) :
    irreducibleSupport X hX (coordBoolFamily (Fin 4)) 2 η = ({0, 1} : Finset (Fin 4)) := by
  let F := coordBoolFamily (Fin 4)
  have hunif : ∀ i : Fin 4, (subsetUniformPMF X hX).map (fun x ↦ x i) = PMF.uniformFintype Bool :=
    fun i ↦ subsetUniformPMF_map_coord_eq_uniform X hX hcardX i (hcount i)
  have hJ1 : ∀ i : Fin 4, subsetFamilyNegentropy X hX F {i} = 0 := fun i ↦ by
    rw [subsetFamilyNegentropy_singleton, subsetNegentropy_eq_zero_iff]; exact hunif i
  have hJ01 := subsetFamilyNegentropy_pair_const_eq_log_two X hX
    (by decide : (0 : Fin 4) ≠ 1) h01 (hunif 0)
  have hsub_eq : irreducibleSubfamilies X hX F 2 η = {{0, 1}} :=
    irreducibleSubfamilies_two_eq_of_singletons_zero X hX hη.1 hJ1 {{0, 1}}
      (fun S hS ↦ by
        rw [Finset.mem_singleton.mp hS]
        exact mem_irreducibleSubfamilies_pair_of_single_zero X hX le_rfl η (by decide)
          (hJ1 0) (hJ1 1) (by rw [hJ01]; exact hη.2))
      fun i j hij hnot ↦ subsetFamilyNegentropy_pair_zero_of_injOn X hX hcardX hij.ne
        (hinj i j hij (by rintro ⟨⟩; exact hnot (Finset.mem_singleton_self _)))
  ext a; rw [mem_irreducibleSupport_iff, hsub_eq]; simp

/-- Positive non-degenerate witness on `Fin 4 → Bool`: the two disjoint dense subsets
`A = {x | x 1 = x 0 ∧ xor (x 0) (xor (x 2) (x 3)) = false}` and
`B = {x | x 1 = x 0 ∧ xor (x 0) (xor (x 2) (x 3)) = true}` both have density `1 / 4` and equal
nonempty irreducible support `{0, 1}` at scale `k = 2` for every `η ∈ (0, Real.log 2]`, with
zero total variation distance on `{0, 1}` and therefore on every `T` with `#T ≤ 2`. -/
theorem closeDistributions_fin_four_witness {η : ℝ} (hη : η ∈ Set.Ioc 0 (Real.log 2)) :
    let A : Finset (Fin 4 → Bool) :=
      Finset.univ.filter fun x ↦ x 1 = x 0 ∧ xor (x 0) (xor (x 2) (x 3)) = false
    let B : Finset (Fin 4 → Bool) :=
      Finset.univ.filter fun x ↦ x 1 = x 0 ∧ xor (x 0) (xor (x 2) (x 3)) = true
    let F := coordBoolFamily (Fin 4)
    ∃ (hA : A.Nonempty) (hB : B.Nonempty),
      Disjoint A B ∧ subsetDensity A = 1 / 4 ∧ subsetDensity B = 1 / 4 ∧
      irreducibleSupport A hA F 2 η = ({0, 1} : Finset (Fin 4)) ∧
      irreducibleSupport A hA F 2 η = irreducibleSupport B hB F 2 η ∧
      subsetTV A hA B hB (fun x (a : irreducibleSupport A hA F 2 η) ↦ F a.1 x) = 0 ∧
      ∀ T : Finset (Fin 4), #T ≤ 2 → subsetTV A hA B hB (fun x (a : T) ↦ F a.1 x) ≤
        10 * (2 : ℝ) ^ 2 * Real.sqrt (2 : ℝ) * η ^ ((1 : ℝ) / 4) := by
  intro A B F
  have hA : A.Nonempty := ⟨fun _ ↦ false, by decide⟩
  have hB : B.Nonempty := ⟨fun i ↦ decide (i = 3), by decide⟩
  have hcardA : #A = 4 := by decide
  have hcardB : #B = 4 := by decide
  have hxor_cancel : ∀ a b c a' b' c' : Bool, xor a (xor b c) = xor a' (xor b' c') →
      ((a = a' ∧ b = b') ∨ (a = a' ∧ c = c') ∨ (b = b' ∧ c = c')) →
      a = a' ∧ b = b' ∧ c = c' := by decide
  have hinj_aux : ∀ (bval : Bool) (i j : Fin 4), i < j → (i, j) ≠ (0, 1) →
      Set.InjOn (fun x : Fin 4 → Bool ↦ (x i, x j))
        ((Finset.univ.filter fun x : Fin 4 → Bool ↦
          x 1 = x 0 ∧ xor (x 0) (xor (x 2) (x 3)) = bval) : Set (Fin 4 → Bool)) := by
    intro bval i j hij h01 x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hpi : x i = y i ∧ x j = y j := Prod.mk.inj hxy
    have h023 : x 0 = y 0 ∧ x 2 = y 2 ∧ x 3 = y 3 := by
      refine hxor_cancel (x 0) (x 2) (x 3) (y 0) (y 2) (y 3) (hx.2.trans hy.2.symm) ?_
      fin_cases i <;> fin_cases j <;> simp_all
    ext k; fin_cases k
    · exact h023.1
    · exact hx.1.trans (h023.1.trans hy.1.symm)
    · exact h023.2.1
    · exact h023.2.2
  have hIA : irreducibleSupport A hA F 2 η = ({0, 1} : Finset (Fin 4)) :=
    fin_four_irreducibleSupport_eq_pair hA hcardA (fun x hx ↦ (Finset.mem_filter.mp hx).2.1.symm)
      (fun i b ↦ by fin_cases i <;> cases b <;> decide) (hinj_aux false) hη
  have hIB : irreducibleSupport B hB F 2 η = ({0, 1} : Finset (Fin 4)) :=
    fin_four_irreducibleSupport_eq_pair hB hcardB (fun x hx ↦ (Finset.mem_filter.mp hx).2.1.symm)
      (fun i b ↦ by fin_cases i <;> cases b <;> decide) (hinj_aux true) hη
  have hTV0 : subsetTV A hA B hB (fun x (a : irreducibleSupport A hA F 2 η) ↦ F a.1 x) = 0 := by
    rw [subsetTV_restrict_congr A hA B hB F hIA, subsetTV_eq_sum_abs]
    refine Finset.sum_eq_zero fun y _ ↦ ?_; simp_rw [subsetProb_eq_card_filter_div, hcardA, hcardB]
    have heq_f : ∀ (X : Finset (Fin 4 → Bool)),
        (X.filter fun x ↦ (fun a : ({0, 1} : Finset (Fin 4)) ↦ F a.1 x) = y) =
          X.filter fun x ↦ x 0 = y ⟨0, by decide⟩ ∧ x 1 = y ⟨1, by decide⟩ := fun X ↦ by
      ext x; simp only [Finset.mem_filter, funext_iff]
      refine ⟨fun ⟨hx, hall⟩ ↦ ⟨hx, hall ⟨0, by decide⟩, hall ⟨1, by decide⟩⟩,
        fun ⟨hx, h0, h1⟩ ↦ ⟨hx, fun ⟨a, ha⟩ ↦ ?_⟩⟩
      fin_cases a
      · exact h0
      · exact h1
      · simp at ha
      · simp at ha
    have hcnt : #(A.filter fun x ↦ (fun a : ({0, 1} : Finset (Fin 4)) ↦ F a.1 x) = y) =
        #(B.filter fun x ↦ (fun a : ({0, 1} : Finset (Fin 4)) ↦ F a.1 x) = y) := by
      rw [heq_f A, heq_f B]; cases h0 : y ⟨0, by decide⟩ <;> cases h1 : y ⟨1, by decide⟩ <;> decide
    rw [hcnt, sub_self, abs_zero]
  refine ⟨hA, hB, by decide, ?_, ?_, hIA, hIA.trans hIB.symm, hTV0, fun T hTk ↦ ?_⟩
  · rw [subsetDensity_def, hcardA, Fintype.card_fin]; norm_num
  · rw [subsetDensity_def, hcardB, Fintype.card_fin]; norm_num
  · refine subsetTV_le_of_eq_irreducibleSupport (k := 2) (D₀ := 2) (by norm_num) (by norm_num)
      hη.1 F (fun _ ↦ by simp) A hA B hB (hIA.trans hIB.symm) ?_ hTk
    rw [hTV0]; exact hη.1.le

end PositiveWitness

end Papers.arxiv_2309_14229
end
