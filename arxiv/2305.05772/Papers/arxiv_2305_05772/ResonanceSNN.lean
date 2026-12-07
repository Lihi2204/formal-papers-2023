module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard A. Moser, Michael Lunglmayr,
   "Spiking Neural Networks in the Alexiewicz Topology: A New Perspective on Analysis and Error
   Bounds", arXiv:2305.05772 (v2), https://arxiv.org/abs/2305.05772v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2305_05772.LIF
public import Papers.arxiv_2305_05772.Stability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Resonance Lower Bound and Global SNN Lipschitz-Style Bounds

Formalizes the three-spike resonance witness and lower bound `γ(α) ∈ [2, 3]` for
`0 < α < ∞`, the global layer-wise Lipschitz-style error bound for
feedforward SNNs, a counterexample and sharp
repair for the literal `Γ_α(x) = ⌈γ(α) x⌉` composition formula in Theorem 4, Eq. (28), and a
concrete witness for the three-layer SNN in Eq. (39) of Moser & Lunglmayr
(`arXiv:2305.05772v2`).
-/

public section

open Finset Function Set MeasureTheory PaperLib PaperLib.MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_05772

/-! ### Private Spike-Evaluation Helpers -/

private lemma truncZero_eq_int {x : ℝ} {n : ℤ} (h1 : (n : ℝ) ≤ x) (h2 : x < (n : ℝ) + 1)
    (hn : 0 ≤ n) : Real.truncZero x = n := by
  rw [Real.truncZero_of_nonneg (le_trans (by exact_mod_cast hn) h1)]
  exact Int.floor_eq_iff.mpr ⟨h1, h2⟩

private lemma truncZero_eq_neg_int {x : ℝ} {n : ℤ} (h1 : -((n : ℝ) + 1) < x) (h2 : x ≤ -(n : ℝ))
    (hn : 0 ≤ n) : Real.truncZero x = -n := by
  rw [Real.truncZero_of_nonpos (le_trans h2 (by exact_mod_cast (neg_nonpos.mpr hn))), neg_inj]
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma fireSpike_one_int {x : ℝ} {n : ℤ} (h1 : (n : ℝ) ≤ x) (h2 : x < (n : ℝ) + 1)
    (hn : 0 ≤ n) : fireSpike .resetToMod 1 x = ((n : ℝ), x - (n : ℝ)) := by
  rw [fireSpike_resetToMod_eq zero_lt_one, div_one, mul_one, truncZero_eq_int h1 h2 hn]

private lemma fireSpike_one_neg_int {x : ℝ} {n : ℤ} (h1 : -((n : ℝ) + 1) < x) (h2 : x ≤ -(n : ℝ))
    (hn : 0 ≤ n) : fireSpike .resetToMod 1 x = (-(n : ℝ), x + (n : ℝ)) := by
  rw [fireSpike_resetToMod_eq zero_lt_one, div_one, mul_one, truncZero_eq_neg_int h1 h2 hn,
    Int.cast_neg, sub_neg_eq_add]

private lemma ceil_eq_succ {x : ℝ} {n : ℕ} (h1 : (n : ℝ) < x) (h2 : x ≤ ((n + 1 : ℕ) : ℝ)) :
    Nat.ceil x = n + 1 :=
  le_antisymm (Nat.ceil_le.mpr h2) (Nat.succ_le_of_lt (Nat.lt_ceil.mpr h1))

private lemma sum_fin_congr {M : Type*} [AddCommMonoid M] {m n : ℕ} (h : m = n)
    (f : Fin m → M) : ∑ k : Fin m, f k = ∑ k : Fin n, f ⟨k.1, h.symm ▸ k.2⟩ := by
  subst h; rfl

private lemma sum_fin_one {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 1)
    (f : Fin n → M) : ∑ j : Fin n, f j = f ⟨0, by omega⟩ := by
  subst hn; exact Fin.sum_univ_one f

private lemma sum_fin_two {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 2)
    (f : Fin n → M) : ∑ j : Fin n, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; exact Fin.sum_univ_two f

private lemma sum_fin_three {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 3)
    (f : Fin n → M) :
    ∑ j : Fin n, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  subst hn; exact Fin.sum_univ_three f

private lemma alexiewiczNorm_finset_sum_le {ι : Type*} (α : ℝ≥0∞) (s : Finset ι)
    (f : ι → (ℝ →₀ ℝ)) : alexiewiczNorm α (∑ i ∈ s, f i) ≤ ∑ i ∈ s, alexiewiczNorm α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (alexiewiczNorm_add_le α _ _).trans (add_le_add le_rfl ih)

private lemma alexiewiczNorm_two_spikes (α : ℝ≥0∞) {t₁ t₂ a b : ℝ} (ht : t₁ < t₂) :
    alexiewiczNorm α (Finsupp.single t₁ a + Finsupp.single t₂ b) =
      max |a| |a * dampedKernel α (t₂ - t₁) + b| := by
  set δ : ℝ →₀ ℝ := Finsupp.single t₁ a + Finsupp.single t₂ b
  have hsupp : δ.support ⊆ {t₁, t₂} := by
    intro u hu; rw [Finsupp.mem_support_iff] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h; push Not at h
    exact hu (by simp [δ, Finsupp.single_eq_of_ne h.1, Finsupp.single_eq_of_ne h.2])
  have hd1 : dampedPartialSum α δ t₁ = a := by
    simp [δ, dampedPartialSum_add, dampedPartialSum_single, ht.not_ge]
  have hd2 : dampedPartialSum α δ t₂ = a * dampedKernel α (t₂ - t₁) + b := by
    simp [δ, dampedPartialSum_add, dampedPartialSum_single, ht.le]
  rw [alexiewiczNorm_eq_sup_finset α hsupp ⟨t₁, by simp⟩]
  refine le_antisymm (Finset.max'_le _ _ _ ?_)
    (max_le (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨t₁, by simp, by rw [hd1]⟩))
      (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨t₂, by simp, by rw [hd2]⟩)))
  rintro y hy; rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · rw [hd1]; exact le_max_left _ _
  · rw [hd2]; exact le_max_right _ _

private lemma orderEmbOfFin_eq_of_image {n : ℕ} (t : Fin n ↪o ℝ) {S : Finset ℝ}
    (hS : S = Finset.univ.image t) :
    ∃ hcard : S.card = n, ∀ k : Fin S.card, S.orderEmbOfFin rfl k = t ⟨k.1, hcard ▸ k.2⟩ := by
  have hcard : S.card = n := by
    rw [hS, Finset.card_image_of_injective _ t.injective, Finset.card_fin]
  refine ⟨hcard, fun k ↦ ?_⟩
  let f : Fin S.card ↪o ℝ :=
    OrderEmbedding.ofStrictMono (fun i ↦ t ⟨i.1, hcard ▸ i.2⟩) (fun _ _ hij ↦ t.strictMono hij)
  have hf : f = S.orderEmbOfFin rfl := Finset.orderEmbOfFin_unique' rfl fun i ↦
    hS ▸ Finset.mem_image_of_mem _ (mem_univ _)
  exact (congrFun (congrArg DFunLike.coe hf) k).symm

private lemma lif_two_spikes {ϑ : ℝ} (α : ℝ≥0∞) {t₁ t₂ a b : ℝ}
    (ht : t₁ < t₂) (ha : a ≠ 0) (hb : b ≠ 0) :
    let p₁ := fireSpike .resetToMod ϑ a
    let p₂ := fireSpike .resetToMod ϑ (p₁.2 * dampedKernel α (t₂ - t₁) + b)
    lif .resetToMod ϑ α (Finsupp.single t₁ a + Finsupp.single t₂ b) =
      Finsupp.single t₁ p₁.1 + Finsupp.single t₂ p₂.1 := by
  intro p₁ p₂; set η : ℝ →₀ ℝ := Finsupp.single t₁ a + Finsupp.single t₂ b
  let t : Fin 2 ↪o ℝ := OrderEmbedding.ofStrictMono ![t₁, t₂] (fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all)
  have hη1 : η t₁ = a := by simp [η, Finsupp.single_eq_of_ne ht.ne]
  have hη2 : η t₂ = b := by simp [η, Finsupp.single_eq_of_ne ht.ne']
  have hsupp : η.support = Finset.univ.image t := by
    ext u; simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hu ↦ ?_, fun ⟨i, hi⟩ ↦ by
      subst hi
      fin_cases i
      · change η t₁ ≠ 0; rwa [hη1]
      · change η t₂ ≠ 0; rwa [hη2]⟩
    by_cases h1 : u = t₁
    · exact ⟨0, h1.symm⟩
    · by_cases h2 : u = t₂
      · exact ⟨1, h2.symm⟩
      · exact absurd (by simp [η, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]) hu
  obtain ⟨hcard, hemb⟩ := orderEmbOfFin_eq_of_image t hsupp
  have he0 : η.support.orderEmbOfFin rfl ⟨0, by omega⟩ = t₁ :=
    (hemb ⟨0, by omega⟩).trans rfl
  have he1 : η.support.orderEmbOfFin rfl ⟨1, by omega⟩ = t₂ :=
    (hemb ⟨1, by omega⟩).trans rfl
  have htr0 : lifTrace .resetToMod ϑ α η ⟨0, by omega⟩ = p₁ := by rw [lifTrace_zero, he0, hη1]
  have htr1 : lifTrace .resetToMod ϑ α η ⟨1, by omega⟩ = p₂ := by
    rw [lifTrace_succ]; dsimp only; rw [htr0, he1, he0, hη2]
  rw [lif_def, sum_fin_congr hcard, Fin.sum_univ_two]
  change Finsupp.single (η.support.orderEmbOfFin rfl ⟨0, by omega⟩)
      (lifTrace .resetToMod ϑ α η ⟨0, by omega⟩).1 +
    Finsupp.single (η.support.orderEmbOfFin rfl ⟨1, by omega⟩)
      (lifTrace .resetToMod ϑ α η ⟨1, by omega⟩).1 = _
  rw [he0, he1, htr0, htr1]

private lemma lif_three_spikes {ϑ : ℝ} (α : ℝ≥0∞) {t₁ t₂ t₃ a b c : ℝ}
    (h12 : t₁ < t₂) (h23 : t₂ < t₃) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    let p₁ := fireSpike .resetToMod ϑ a
    let p₂ := fireSpike .resetToMod ϑ (p₁.2 * dampedKernel α (t₂ - t₁) + b)
    let p₃ := fireSpike .resetToMod ϑ (p₂.2 * dampedKernel α (t₃ - t₂) + c)
    lif .resetToMod ϑ α (Finsupp.single t₁ a + Finsupp.single t₂ b + Finsupp.single t₃ c) =
      Finsupp.single t₁ p₁.1 + Finsupp.single t₂ p₂.1 + Finsupp.single t₃ p₃.1 := by
  intro p₁ p₂ p₃; set η : ℝ →₀ ℝ := Finsupp.single t₁ a + Finsupp.single t₂ b + Finsupp.single t₃ c
  have h13 : t₁ < t₃ := h12.trans h23
  let t : Fin 3 ↪o ℝ := OrderEmbedding.ofStrictMono ![t₁, t₂, t₃] (fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all)
  have hη1 : η t₁ = a := by
    simp [η, Finsupp.single_eq_of_ne h12.ne, Finsupp.single_eq_of_ne h13.ne]
  have hη2 : η t₂ = b := by
    simp [η, Finsupp.single_eq_of_ne h12.ne', Finsupp.single_eq_of_ne h23.ne]
  have hη3 : η t₃ = c := by
    simp [η, Finsupp.single_eq_of_ne h13.ne', Finsupp.single_eq_of_ne h23.ne']
  have hsupp : η.support = Finset.univ.image t := by
    ext u; simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hu ↦ ?_, fun ⟨i, hi⟩ ↦ by
      subst hi
      fin_cases i
      · change η t₁ ≠ 0; rwa [hη1]
      · change η t₂ ≠ 0; rwa [hη2]
      · change η t₃ ≠ 0; rwa [hη3]⟩
    by_cases h1 : u = t₁
    · exact ⟨0, h1.symm⟩
    · by_cases h2 : u = t₂
      · exact ⟨1, h2.symm⟩
      · by_cases h3 : u = t₃
        · exact ⟨2, h3.symm⟩
        · exact absurd (by simp [η, Finsupp.single_eq_of_ne h1,
            Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3]) hu
  obtain ⟨hcard, hemb⟩ := orderEmbOfFin_eq_of_image t hsupp
  have he0 : η.support.orderEmbOfFin rfl ⟨0, by omega⟩ = t₁ :=
    (hemb ⟨0, by omega⟩).trans rfl
  have he1 : η.support.orderEmbOfFin rfl ⟨1, by omega⟩ = t₂ :=
    (hemb ⟨1, by omega⟩).trans rfl
  have he2 : η.support.orderEmbOfFin rfl ⟨2, by omega⟩ = t₃ :=
    (hemb ⟨2, by omega⟩).trans rfl
  have htr0 : lifTrace .resetToMod ϑ α η ⟨0, by omega⟩ = p₁ := by rw [lifTrace_zero, he0, hη1]
  have htr1 : lifTrace .resetToMod ϑ α η ⟨1, by omega⟩ = p₂ := by
    rw [lifTrace_succ]; dsimp only; rw [htr0, he1, he0, hη2]
  have htr2 : lifTrace .resetToMod ϑ α η ⟨2, by omega⟩ = p₃ := by
    rw [lifTrace_succ]; dsimp only; rw [htr1, he2, he1, hη3]
  rw [lif_def, sum_fin_congr hcard, Fin.sum_univ_three]
  change Finsupp.single (η.support.orderEmbOfFin rfl ⟨0, by omega⟩)
      (lifTrace .resetToMod ϑ α η ⟨0, by omega⟩).1 +
    Finsupp.single (η.support.orderEmbOfFin rfl ⟨1, by omega⟩)
      (lifTrace .resetToMod ϑ α η ⟨1, by omega⟩).1 +
    Finsupp.single (η.support.orderEmbOfFin rfl ⟨2, by omega⟩)
      (lifTrace .resetToMod ϑ α η ⟨2, by omega⟩).1 = _
  rw [he0, he1, he2, htr0, htr1, htr2]

/-! ### Resonance Witness and Lower Bound -/

/-- Base three-spike input train `η = -(3/2) δ_ε + δ_{2ε} + (3/2) δ_{3ε}`. -/
@[nolint defsWithUnderscore]
noncomputable def resonanceExampleEta (ε : ℝ) : ℝ →₀ ℝ :=
  Finsupp.single ε (-(3 / 2)) + Finsupp.single (2 * ε) 1 + Finsupp.single (3 * ε) (3 / 2)

theorem resonanceExampleEta_def (ε : ℝ) : resonanceExampleEta ε =
    Finsupp.single ε (-(3 / 2)) + Finsupp.single (2 * ε) 1 + Finsupp.single (3 * ε) (3 / 2) := by
  rfl

/-- Perturbation spike train `ν = δ_ε - δ_{2ε} + δ_{3ε}`. -/
@[nolint defsWithUnderscore]
noncomputable def resonanceExampleNu (ε : ℝ) : ℝ →₀ ℝ :=
  Finsupp.single ε 1 - Finsupp.single (2 * ε) 1 + Finsupp.single (3 * ε) 1

theorem resonanceExampleNu_def (ε : ℝ) : resonanceExampleNu ε =
    Finsupp.single ε 1 - Finsupp.single (2 * ε) 1 + Finsupp.single (3 * ε) 1 := by
  rfl

/-- The perturbation spike train `ν = δ_ε - δ_{2ε} + δ_{3ε}` has unit `‖·‖_{A, α}` norm for
every `α ∈ [0, ∞]` and every `ε > 0`. -/
theorem resonance_example_nu_norm {ε : ℝ} (hε : 0 < ε) (α : ℝ≥0∞) :
    alexiewiczNorm α (resonanceExampleNu ε) = 1 := by
  rw [resonanceExampleNu_def]
  set ν : ℝ →₀ ℝ := Finsupp.single ε 1 - Finsupp.single (2 * ε) 1 + Finsupp.single (3 * ε) 1
  have h12 : ε < 2 * ε := by linarith
  have h23 : 2 * ε < 3 * ε := by linarith
  have h13 : ε < 3 * ε := by linarith
  let r : ℝ := dampedKernel α ε
  have hr0 : 0 ≤ r := dampedKernel_nonneg α ε
  have hr1 : r ≤ 1 := dampedKernel_le_one hε.le
  have hr2 : dampedKernel α (2 * ε) = r * r := by
    rw [show 2 * ε = ε + ε by ring, dampedKernel_add α hε.le hε.le]
  have hd1 : dampedPartialSum α ν ε = 1 := by
    simp [ν, dampedPartialSum_add, dampedPartialSum_sub, dampedPartialSum_single, h12.not_ge,
      h13.not_ge]
  have hd2 : dampedPartialSum α ν (2 * ε) = r - 1 := by
    simp only [ν, dampedPartialSum_add, dampedPartialSum_sub, dampedPartialSum_single, h12.le,
      h23.not_ge, le_refl, ↓reduceIte, sub_self, dampedKernel_zero, mul_one, one_mul, add_zero]
    rw [show 2 * ε - ε = ε by ring]
  have hd3 : dampedPartialSum α ν (3 * ε) = r * r - r + 1 := by
    simp only [ν, dampedPartialSum_add, dampedPartialSum_sub, dampedPartialSum_single, h13.le,
      h23.le, le_refl, ↓reduceIte, sub_self, dampedKernel_zero, mul_one, one_mul]
    rw [show 3 * ε - ε = 2 * ε by ring, show 3 * ε - 2 * ε = ε by ring, hr2]
  have hsupp : ν.support ⊆ {ε, 2 * ε, 3 * ε} := by
    intro u hu; rw [Finsupp.mem_support_iff] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]; by_contra h; push Not at h
    exact hu (by simp [ν, Finsupp.single_eq_of_ne h.1, Finsupp.single_eq_of_ne h.2.1,
      Finsupp.single_eq_of_ne h.2.2])
  rw [alexiewiczNorm_eq_sup_finset α hsupp ⟨ε, by simp⟩]
  refine le_antisymm (Finset.max'_le _ _ _ ?_)
    (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨ε, by simp, by rw [hd1, abs_one]⟩))
  rintro y hy; rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · rw [hd1, abs_one]
  · rw [hd2, abs_le]; constructor <;> linarith
  · rw [hd3, abs_le]
    exact ⟨by nlinarith [sq_nonneg (r - 1 / 2)],
      by nlinarith [mul_nonpos_of_nonneg_of_nonpos hr0 (sub_nonpos.mpr hr1)]⟩

private lemma lif_resonance_eta_add_nu {ε : ℝ} (hε : 0 < ε) (α : ℝ≥0∞) :
    lif .resetToMod 1 α (resonanceExampleEta ε + resonanceExampleNu ε) =
      Finsupp.single (3 * ε) 2 := by
  have hsum : resonanceExampleEta ε + resonanceExampleNu ε =
      Finsupp.single ε (-(1 / 2)) + Finsupp.single (3 * ε) (5 / 2) := by
    ext u; simp only [resonanceExampleEta_def, resonanceExampleNu_def, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.single_apply]; split_ifs <;> ring
  rw [hsum]
  have h := lif_two_spikes (ϑ := 1) α (a := -(1 / 2)) (b := 5 / 2)
    (show ε < 3 * ε by linarith) (by norm_num) (by norm_num)
  dsimp only at h
  have hr0 : 0 ≤ dampedKernel α (3 * ε - ε) := dampedKernel_nonneg α _
  have hr1 : dampedKernel α (3 * ε - ε) ≤ 1 := dampedKernel_le_one (by linarith)
  rw [h, fireSpike_one_neg_int (n := 0) (by norm_num) (by norm_num) (by norm_num)]
  dsimp only; rw [Int.cast_zero, add_zero,
    fireSpike_one_int (n := 2) (by linarith) (by linarith) (by norm_num)]; simp

private lemma lif_resonance_eta_expand {ε : ℝ} (hε : 0 < ε) (α : ℝ≥0∞) :
    lif .resetToMod 1 α (resonanceExampleEta ε) =
      Finsupp.single ε (-1) +
        Finsupp.single (2 * ε) (fireSpike .resetToMod 1 (-(1 / 2) * dampedKernel α ε + 1)).1 +
        Finsupp.single (3 * ε)
          (fireSpike .resetToMod 1
            ((fireSpike .resetToMod 1 (-(1 / 2) * dampedKernel α ε + 1)).2 *
              dampedKernel α ε + 3 / 2)).1 := by
  rw [resonanceExampleEta_def]
  have h := lif_three_spikes (ϑ := 1) α (a := -(3 / 2)) (b := 1) (c := 3 / 2)
    (show ε < 2 * ε by linarith) (show 2 * ε < 3 * ε by linarith)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  rw [h, fireSpike_one_neg_int (x := -(3 / 2)) (n := 1) (by norm_num) (by norm_num) (by norm_num)]
  dsimp only; norm_num [show 2 * ε - ε = ε by ring, show 3 * ε - 2 * ε = ε by ring]

/-- Exact output perturbation norm for the resonance witness at finite positive leakage
`0 < α < ∞`. -/
theorem resonance_example_eval {ε : ℝ} (hε : 0 < ε) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hα_top : α ≠ ⊤) :
    alexiewiczNorm α (lif .resetToMod 1 α (resonanceExampleEta ε + resonanceExampleNu ε) -
      lif .resetToMod 1 α (resonanceExampleEta ε)) = 1 + Real.exp (-2 * ε * α.toReal) := by
  have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hα_top
  have hr_eq : dampedKernel α ε = Real.exp (-(α.toReal * ε)) := dampedKernel_of_ne_top hα_top ε
  have hr_pos : 0 < dampedKernel α ε := by rw [hr_eq]; positivity
  have hr_lt1 : dampedKernel α ε < 1 := by rw [hr_eq, Real.exp_lt_one_iff]; nlinarith
  have hlif_eta : lif .resetToMod 1 α (resonanceExampleEta ε) =
      Finsupp.single ε (-1) + Finsupp.single (3 * ε) 1 := by
    rw [lif_resonance_eta_expand hε α,
      fireSpike_one_int (n := 0) (by linarith) (by linarith) (by norm_num)]
    dsimp only; rw [Int.cast_zero, sub_zero,
      fireSpike_one_int (n := 1) (by nlinarith)
        (by nlinarith [mul_self_pos.mpr (sub_ne_zero.mpr hr_lt1.ne)]) (by norm_num)]; simp
  have hdiff : lif .resetToMod 1 α (resonanceExampleEta ε + resonanceExampleNu ε) -
      lif .resetToMod 1 α (resonanceExampleEta ε) =
      Finsupp.single ε 1 + Finsupp.single (3 * ε) 1 := by
    rw [lif_resonance_eta_add_nu hε α, hlif_eta]
    ext u; simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  rw [hdiff, alexiewiczNorm_two_spikes α (show ε < 3 * ε by linarith),
    dampedKernel_of_ne_top hα_top, abs_one, one_mul,
    show -(α.toReal * (3 * ε - ε)) = -2 * ε * α.toReal by ring, add_comm]
  have hexp : 0 < Real.exp (-2 * ε * α.toReal) := Real.exp_pos _
  rw [abs_of_pos (by linarith)]; exact max_eq_right (by linarith)

/-- Exact output perturbation norm for the resonance witness at `α = 0`. -/
theorem resonance_example_eval_zero {ε : ℝ} (hε : 0 < ε) :
    alexiewiczNorm 0 (lif .resetToMod 1 0 (resonanceExampleEta ε + resonanceExampleNu ε) -
      lif .resetToMod 1 0 (resonanceExampleEta ε)) = 1 := by
  have hlif_eta : lif .resetToMod 1 0 (resonanceExampleEta ε) =
      Finsupp.single ε (-1) + Finsupp.single (3 * ε) 2 := by
    rw [lif_resonance_eta_expand hε 0, dampedKernel_zero_param,
      fireSpike_one_int (n := 0) (by norm_num) (by norm_num) (by norm_num)]
    dsimp only; rw [Int.cast_zero, sub_zero,
      fireSpike_one_int (n := 2) (by norm_num) (by norm_num) (by norm_num)]; simp
  have hdiff : lif .resetToMod 1 0 (resonanceExampleEta ε + resonanceExampleNu ε) -
      lif .resetToMod 1 0 (resonanceExampleEta ε) = Finsupp.single ε 1 := by
    rw [lif_resonance_eta_add_nu hε 0, hlif_eta]
    ext u; simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  rw [hdiff, alexiewiczNorm_single, abs_one]

/-- Exact output perturbation norm for the resonance witness at `α = ⊤`. -/
theorem resonance_example_eval_top {ε : ℝ} (hε : 0 < ε) :
    alexiewiczNorm ⊤ (lif .resetToMod 1 ⊤ (resonanceExampleEta ε + resonanceExampleNu ε) -
      lif .resetToMod 1 ⊤ (resonanceExampleEta ε)) = 1 := by
  have hlif_eta : lif .resetToMod 1 ⊤ (resonanceExampleEta ε) =
      Finsupp.single ε (-1) + Finsupp.single (2 * ε) 1 + Finsupp.single (3 * ε) 1 := by
    rw [lif_resonance_eta_expand hε ⊤, dampedKernel_top,
      ite_eq_right_iff.mpr (fun h0 ↦ by linarith), mul_zero, zero_add,
      fireSpike_one_int (n := 1) (by norm_num) (by norm_num) (by norm_num)]
    dsimp only; rw [Int.cast_one, sub_self, zero_mul, zero_add,
      fireSpike_one_int (n := 1) (by norm_num) (by norm_num) (by norm_num)]; simp
  rw [lif_resonance_eta_add_nu hε ⊤, hlif_eta]
  have hdiff : Finsupp.single (3 * ε) 2 -
      (Finsupp.single ε (-1) + Finsupp.single (2 * ε) 1 + Finsupp.single (3 * ε) 1) =
      resonanceExampleNu ε := by
    ext u; simp only [resonanceExampleNu_def, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.single_apply]
    split_ifs <;> ring
  rw [hdiff, resonance_example_nu_norm hε ⊤]

/-- Resonance lower bound `2 ≤ γ(α)` for every finite positive leakage `0 < α < ∞`. -/
theorem two_le_lifLipConst_of_pos {α : ℝ≥0∞} (hα0 : α ≠ 0) (hα_top : α ≠ ⊤) :
    2 ≤ lifLipConst α := by
  have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hα_top
  have hα_ne : α.toReal ≠ 0 := hα_pos.ne'
  have hbound : ∀ ε : ℝ, 0 < ε → 1 + Real.exp (-2 * ε * α.toReal) ≤ lifLipConst α := fun ε hε ↦ by
    have h := lif_lipschitz_bound zero_lt_one α (resonanceExampleEta ε) (resonanceExampleNu ε)
    rwa [resonance_example_eval hε hα0 hα_top, resonance_example_nu_norm hε α, div_one,
      Nat.ceil_one, Nat.cast_one, mul_one, mul_one] at h
  by_contra hlt; push Not at hlt
  have hgt1 : 1 < lifLipConst α := by
    linarith [hbound 1 zero_lt_one, Real.exp_pos (-2 * 1 * α.toReal)]
  have hgap_pos : 0 < lifLipConst α - 1 := by linarith
  have hlog_neg : Real.log (lifLipConst α - 1) < 0 := Real.log_neg hgap_pos (by linarith)
  let ε : ℝ := -Real.log (lifLipConst α - 1) / (4 * α.toReal)
  have hε_bound := hbound ε (div_pos (by linarith) (by positivity))
  have harg : -2 * ε * α.toReal = Real.log (lifLipConst α - 1) / 2 := by
    dsimp only [ε]; field_simp; ring
  have hexp_gt : lifLipConst α - 1 < Real.exp (-2 * ε * α.toReal) := by
    calc
      lifLipConst α - 1 = Real.exp (Real.log (lifLipConst α - 1)) := (Real.exp_log hgap_pos).symm
      _ < Real.exp (-2 * ε * α.toReal) := Real.exp_lt_exp.mpr (by rw [harg]; linarith)
  linarith

/-- Resonance interval `γ(α) ∈ [2, 3]` for all `0 < α < ∞`. -/
theorem lifLipConst_mem_Icc_of_pos {α : ℝ≥0∞} (hα0 : α ≠ 0) (hα_top : α ≠ ⊤) :
    lifLipConst α ∈ Set.Icc 2 3 :=
  ⟨two_le_lifLipConst_of_pos hα0 hα_top, lifLipConst_le_three α⟩

/-! ### Global Layer-Wise SNN Bound -/

/-- Single-layer error-propagation operator `v ↦ (γ(α) ⌈(∑_j |W_{i,j}| v_j) / ϑ⌉ ϑ)_i`. -/
@[nolint defsWithUnderscore]
noncomputable def FeedforwardSNN.boundLayer {L : ℕ} (snn : FeedforwardSNN L) (ϑ : ℝ) (α : ℝ≥0∞)
    (k : Fin L) (v : Fin (snn.width k.castSucc) → ℝ) : Fin (snn.width k.succ) → ℝ :=
  fun i ↦ lifLipConst α *
    (Nat.ceil ((∑ j : Fin (snn.width k.castSucc), |snn.weights k i j| * v j) / ϑ) : ℝ) * ϑ

@[simp]
theorem FeedforwardSNN.boundLayer_apply {L : ℕ} (snn : FeedforwardSNN L) (ϑ : ℝ) (α : ℝ≥0∞)
    (k : Fin L) (v : Fin (snn.width k.castSucc) → ℝ) (i : Fin (snn.width k.succ)) :
    snn.boundLayer ϑ α k v i = lifLipConst α *
      (Nat.ceil ((∑ j : Fin (snn.width k.castSucc), |snn.weights k i j| * v j) / ϑ) : ℝ) * ϑ :=
  by rfl

/-- Prefix error bound propagated up to layer `m ≤ L` of a `FeedforwardSNN`. -/
@[nolint defsWithUnderscore]
noncomputable def FeedforwardSNN.boundUpTo {L : ℕ} (snn : FeedforwardSNN L) (ϑ : ℝ) (α : ℝ≥0∞)
    (v₀ : Fin (snn.width 0) → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ L), Fin (snn.width ⟨m, Nat.lt_succ_of_le hm⟩) → ℝ
  | 0, _ => v₀
  | m + 1, hm =>
    snn.boundLayer ϑ α ⟨m, Nat.lt_of_succ_le hm⟩ (snn.boundUpTo ϑ α v₀ m (Nat.le_of_succ_le hm))

@[simp]
theorem FeedforwardSNN.boundUpTo_zero {L : ℕ} (snn : FeedforwardSNN L) (ϑ : ℝ) (α : ℝ≥0∞)
    (v₀ : Fin (snn.width 0) → ℝ) : snn.boundUpTo ϑ α v₀ 0 (Nat.zero_le L) = v₀ := by rfl

@[simp]
theorem FeedforwardSNN.boundUpTo_succ {L : ℕ} (snn : FeedforwardSNN L) (ϑ : ℝ) (α : ℝ≥0∞)
    (v₀ : Fin (snn.width 0) → ℝ) (m : ℕ) (hm : m + 1 ≤ L) :
    snn.boundUpTo ϑ α v₀ (m + 1) hm =
      snn.boundLayer ϑ α ⟨m, Nat.lt_of_succ_le hm⟩
        (snn.boundUpTo ϑ α v₀ m (Nat.le_of_succ_le hm)) := by rfl

/-- Full layer-wise Lipschitz-style error bound across all `L` layers. -/
@[nolint defsWithUnderscore]
noncomputable def FeedforwardSNN.bound {L : ℕ} (snn : FeedforwardSNN L) (ϑ : ℝ) (α : ℝ≥0∞)
    (v₀ : Fin (snn.width 0) → ℝ) : Fin (snn.width (Fin.last L)) → ℝ :=
  snn.boundUpTo ϑ α v₀ L le_rfl

theorem FeedforwardSNN.bound_def {L : ℕ} (snn : FeedforwardSNN L) (ϑ : ℝ) (α : ℝ≥0∞)
    (v₀ : Fin (snn.width 0) → ℝ) :
    snn.bound ϑ α v₀ = snn.boundUpTo ϑ α v₀ L le_rfl := by rfl

/-- At endpoints `α ∈ {0, ⊤}`, `γ(α) = 1` simplifies `boundLayer` to ceiling-scaled sums. -/
theorem FeedforwardSNN.boundLayer_zero_or_top {L : ℕ} (snn : FeedforwardSNN L) (ϑ : ℝ)
    {α : ℝ≥0∞} (hα : α = 0 ∨ α = ⊤) (k : Fin L) (v : Fin (snn.width k.castSucc) → ℝ)
    (i : Fin (snn.width k.succ)) :
    snn.boundLayer ϑ α k v i =
      (Nat.ceil ((∑ j : Fin (snn.width k.castSucc), |snn.weights k i j| * v j) / ϑ) : ℝ) * ϑ := by
  have hγ : lifLipConst α = 1 := by
    rcases hα with rfl | rfl
    · exact lifLipConst_zero
    · exact lifLipConst_top
  rw [snn.boundLayer_apply, hγ, one_mul]

/-- Global layer-wise Lipschitz-style bound for `resetToMod` feedforward SNNs. -/
theorem FeedforwardSNN.lipschitz_bound {L : ℕ} (snn : FeedforwardSNN L) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (α : ℝ≥0∞) (η ν : Fin (snn.width 0) → (ℝ →₀ ℝ)) (j : Fin (snn.width (Fin.last L))) :
    alexiewiczNorm α (snn.eval .resetToMod ϑ α (η + ν) j - snn.eval .resetToMod ϑ α η j) ≤
      snn.bound ϑ α (fun i ↦ alexiewiczNorm α (ν i)) j := by
  have hrec : ∀ (m : ℕ) (hm : m ≤ L) (i : Fin (snn.width ⟨m, Nat.lt_succ_of_le hm⟩)),
      alexiewiczNorm α
        (snn.evalUpTo .resetToMod ϑ α (η + ν) m hm i - snn.evalUpTo .resetToMod ϑ α η m hm i) ≤
        snn.boundUpTo ϑ α (fun r ↦ alexiewiczNorm α (ν r)) m hm i := by
    intro m; induction m with
    | zero =>
      intro hm0 i
      obtain rfl : hm0 = Nat.zero_le L := Subsingleton.elim _ _
      rw [FeedforwardSNN.evalUpTo_zero, FeedforwardSNN.evalUpTo_zero, FeedforwardSNN.boundUpTo_zero]
      change alexiewiczNorm α (η i + ν i - η i) ≤ alexiewiczNorm α (ν i)
      rw [add_sub_cancel_left]
    | succ m ih =>
      intro hm i
      rw [FeedforwardSNN.evalUpTo_succ, FeedforwardSNN.evalUpTo_succ,
        FeedforwardSNN.boundUpTo_succ, FeedforwardSNN.evalLayer_apply,
        FeedforwardSNN.evalLayer_apply, FeedforwardSNN.boundLayer_apply]
      set k : Fin L := ⟨m, Nat.lt_of_succ_le hm⟩
      set y := snn.evalUpTo .resetToMod ϑ α η m (Nat.le_of_succ_le hm)
      set y' := snn.evalUpTo .resetToMod ϑ α (η + ν) m (Nat.le_of_succ_le hm)
      set δ : ℝ →₀ ℝ := ∑ r : Fin (snn.width k.castSucc), snn.weights k i r • (y' r - y r)
      have hsplit : ∑ r : Fin (snn.width k.castSucc), snn.weights k i r • y' r =
          (∑ r : Fin (snn.width k.castSucc), snn.weights k i r • y r) + δ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_sub, add_sub_cancel]
      rw [hsplit]
      have hδ_le : alexiewiczNorm α δ ≤ ∑ r : Fin (snn.width k.castSucc), |snn.weights k i r| *
          snn.boundUpTo ϑ α (fun r ↦ alexiewiczNorm α (ν r)) m (Nat.le_of_succ_le hm) r :=
        (alexiewiczNorm_finset_sum_le α Finset.univ _).trans <|
          (Finset.sum_congr rfl fun r _ ↦ alexiewiczNorm_smul α _ _).trans_le <|
            Finset.sum_le_sum fun r _ ↦
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm) r) (abs_nonneg _)
      have hceil : (Nat.ceil (alexiewiczNorm α δ / ϑ) : ℝ) ≤
          (Nat.ceil ((∑ r : Fin (snn.width k.castSucc), |snn.weights k i r| *
            snn.boundUpTo ϑ α (fun r ↦ alexiewiczNorm α (ν r)) m
              (Nat.le_of_succ_le hm) r) / ϑ) : ℝ) := by
        exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right hδ_le hϑ.le)
      exact (lif_lipschitz_bound hϑ α _ δ).trans <|
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hceil (lifLipConst_nonneg α)) hϑ.le
  exact hrec L le_rfl j

/-- Supremum form of the global layer-wise SNN bound. -/
theorem FeedforwardSNN.iSup_lipschitz_bound {L : ℕ} (snn : FeedforwardSNN L) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (α : ℝ≥0∞) (ν : Fin (snn.width 0) → (ℝ →₀ ℝ)) (j : Fin (snn.width (Fin.last L))) :
    (⨆ η : Fin (snn.width 0) → (ℝ →₀ ℝ),
      alexiewiczNorm α (snn.eval .resetToMod ϑ α (η + ν) j - snn.eval .resetToMod ϑ α η j)) ≤
      snn.bound ϑ α (fun i ↦ alexiewiczNorm α (ν i)) j :=
  ciSup_le fun η ↦ snn.lipschitz_bound hϑ α η ν j

/-! ### Literal `Γ_α` Operator and Counterexample to Theorem 4 -/

/-- Literal coordinate-wise rounding operator `Γ_α(x) = ⌈γ(α) x⌉` from Theorem 4. -/
@[nolint defsWithUnderscore]
noncomputable def paperGamma (α : ℝ≥0∞) (x : ℝ) : ℝ := (Nat.ceil (lifLipConst α * x) : ℝ)

theorem paperGamma_def (α : ℝ≥0∞) (x : ℝ) :
    paperGamma α x = (Nat.ceil (lifLipConst α * x) : ℝ) := by
  rfl

private noncomputable def paperBoundRec {L : ℕ} (snn : FeedforwardSNN L) (α : ℝ≥0∞)
    (v₀ : Fin (snn.width 0) → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ L), Fin (snn.width ⟨m, Nat.lt_succ_of_le hm⟩) → ℝ
  | 0, _ => v₀
  | m + 1, hm =>
    let k : Fin L := ⟨m, Nat.lt_of_succ_le hm⟩
    let prev := paperBoundRec snn α v₀ m (Nat.le_of_succ_le hm)
    fun i ↦ paperGamma α (∑ j : Fin (snn.width k.castSucc), |snn.weights k i j| * prev j)

private lemma paperBoundRec_eq_boundUpTo_of_zero_or_top {L : ℕ} (snn : FeedforwardSNN L)
    {α : ℝ≥0∞} (hα : α = 0 ∨ α = ⊤) (v₀ : Fin (snn.width 0) → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ L) (i : Fin (snn.width ⟨m, Nat.lt_succ_of_le hm⟩)),
      paperBoundRec snn α v₀ m hm i = snn.boundUpTo 1 α v₀ m hm i := by
  have hγ : lifLipConst α = 1 := by
    rcases hα with rfl | rfl
    · exact lifLipConst_zero
    · exact lifLipConst_top
  intro m; induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro hm i; dsimp only [paperBoundRec]
    rw [FeedforwardSNN.boundUpTo_succ, FeedforwardSNN.boundLayer_apply, paperGamma_def, hγ,
      one_mul, div_one, mul_one, one_mul]
    congr 2; exact Finset.sum_congr rfl fun r _ ↦ by rw [ih (Nat.le_of_succ_le hm) r]

private lemma boundUpTo_mono {L : ℕ} (snn : FeedforwardSNN L) {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞)
    {v₁ v₂ : Fin (snn.width 0) → ℝ} (hv : ∀ i, v₁ i ≤ v₂ i) :
    ∀ (m : ℕ) (hm : m ≤ L) (i : Fin (snn.width ⟨m, Nat.lt_succ_of_le hm⟩)),
      snn.boundUpTo ϑ α v₁ m hm i ≤ snn.boundUpTo ϑ α v₂ m hm i := by
  intro m; induction m with
  | zero => intro _ i; exact hv i
  | succ m ih =>
    intro hm i
    rw [FeedforwardSNN.boundUpTo_succ, FeedforwardSNN.boundUpTo_succ,
      FeedforwardSNN.boundLayer_apply, FeedforwardSNN.boundLayer_apply]
    have hsum :
        (∑ r : Fin (snn.width (⟨m, Nat.lt_of_succ_le hm⟩ : Fin L).castSucc),
          |snn.weights ⟨m, Nat.lt_of_succ_le hm⟩ i r| *
            snn.boundUpTo ϑ α v₁ m (Nat.le_of_succ_le hm) r) ≤
        ∑ r : Fin (snn.width (⟨m, Nat.lt_of_succ_le hm⟩ : Fin L).castSucc),
          |snn.weights ⟨m, Nat.lt_of_succ_le hm⟩ i r| *
            snn.boundUpTo ϑ α v₂ m (Nat.le_of_succ_le hm) r :=
      Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm) r) (abs_nonneg _)
    have hceil :
        (Nat.ceil ((∑ r : Fin (snn.width (⟨m, Nat.lt_of_succ_le hm⟩ : Fin L).castSucc),
          |snn.weights ⟨m, Nat.lt_of_succ_le hm⟩ i r| *
            snn.boundUpTo ϑ α v₁ m (Nat.le_of_succ_le hm) r) / ϑ) : ℝ) ≤
        (Nat.ceil ((∑ r : Fin (snn.width (⟨m, Nat.lt_of_succ_le hm⟩ : Fin L).castSucc),
          |snn.weights ⟨m, Nat.lt_of_succ_le hm⟩ i r| *
            snn.boundUpTo ϑ α v₂ m (Nat.le_of_succ_le hm) r) / ϑ) : ℝ) := by
      exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right hsum hϑ.le)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hceil (lifLipConst_nonneg α)) hϑ.le

/-- Prefix composition of `Γ_α ∘ |W^{(k)}|` starting from `Γ_α(‖ν_i‖_{A, α})`. -/
@[nolint defsWithUnderscore]
noncomputable def FeedforwardSNN.paperBoundUpTo {L : ℕ} (snn : FeedforwardSNN L) (α : ℝ≥0∞)
    (ν : Fin (snn.width 0) → (ℝ →₀ ℝ)) (m : ℕ) (hm : m ≤ L) :
    Fin (snn.width ⟨m, Nat.lt_succ_of_le hm⟩) → ℝ :=
  paperBoundRec snn α (fun i ↦ paperGamma α (alexiewiczNorm α (ν i))) m hm

@[simp]
theorem FeedforwardSNN.paperBoundUpTo_zero {L : ℕ} (snn : FeedforwardSNN L) (α : ℝ≥0∞)
    (ν : Fin (snn.width 0) → (ℝ →₀ ℝ)) :
    snn.paperBoundUpTo α ν 0 (Nat.zero_le L) =
      fun i ↦ paperGamma α (alexiewiczNorm α (ν i)) := by rfl

@[simp]
theorem FeedforwardSNN.paperBoundUpTo_succ {L : ℕ} (snn : FeedforwardSNN L) (α : ℝ≥0∞)
    (ν : Fin (snn.width 0) → (ℝ →₀ ℝ)) (m : ℕ) (hm : m + 1 ≤ L) :
    snn.paperBoundUpTo α ν (m + 1) hm = fun i ↦ paperGamma α
      (∑ j : Fin (snn.width (⟨m, Nat.lt_of_succ_le hm⟩ : Fin L).castSucc),
        |snn.weights ⟨m, Nat.lt_of_succ_le hm⟩ i j| *
          snn.paperBoundUpTo α ν m (Nat.le_of_succ_le hm) j) := by rfl

/-- Full literal right-hand side of Theorem 4, Eq. (28) with inner `Γ_α`. -/
@[nolint defsWithUnderscore]
noncomputable def FeedforwardSNN.paperBound {L : ℕ} (snn : FeedforwardSNN L) (α : ℝ≥0∞)
    (ν : Fin (snn.width 0) → (ℝ →₀ ℝ)) : Fin (snn.width (Fin.last L)) → ℝ :=
  snn.paperBoundUpTo α ν L le_rfl

theorem FeedforwardSNN.paperBound_def {L : ℕ} (snn : FeedforwardSNN L) (α : ℝ≥0∞)
    (ν : Fin (snn.width 0) → (ℝ →₀ ℝ)) :
    snn.paperBound α ν = snn.paperBoundUpTo α ν L le_rfl := by rfl

/-- Variant of Theorem 4, Eq. (28) applying `Γ_α` at each layer without the extra inner `Γ_α`. -/
@[nolint defsWithUnderscore]
noncomputable def FeedforwardSNN.paperBoundNoInnerUpTo {L : ℕ} (snn : FeedforwardSNN L) (α : ℝ≥0∞)
    (ν : Fin (snn.width 0) → (ℝ →₀ ℝ)) (m : ℕ) (hm : m ≤ L) :
    Fin (snn.width ⟨m, Nat.lt_succ_of_le hm⟩) → ℝ :=
  paperBoundRec snn α (fun i ↦ alexiewiczNorm α (ν i)) m hm

@[simp]
theorem FeedforwardSNN.paperBoundNoInnerUpTo_zero {L : ℕ} (snn : FeedforwardSNN L) (α : ℝ≥0∞)
    (ν : Fin (snn.width 0) → (ℝ →₀ ℝ)) :
    snn.paperBoundNoInnerUpTo α ν 0 (Nat.zero_le L) =
      fun i ↦ alexiewiczNorm α (ν i) := by rfl

@[simp]
theorem FeedforwardSNN.paperBoundNoInnerUpTo_succ {L : ℕ} (snn : FeedforwardSNN L) (α : ℝ≥0∞)
    (ν : Fin (snn.width 0) → (ℝ →₀ ℝ)) (m : ℕ) (hm : m + 1 ≤ L) :
    snn.paperBoundNoInnerUpTo α ν (m + 1) hm = fun i ↦ paperGamma α
      (∑ j : Fin (snn.width (⟨m, Nat.lt_of_succ_le hm⟩ : Fin L).castSucc),
        |snn.weights ⟨m, Nat.lt_of_succ_le hm⟩ i j| *
          snn.paperBoundNoInnerUpTo α ν m (Nat.le_of_succ_le hm) j) := by rfl

/-- Full variant of Theorem 4, Eq. (28) without the extra inner `Γ_α`. -/
@[nolint defsWithUnderscore]
noncomputable def FeedforwardSNN.paperBoundNoInner {L : ℕ} (snn : FeedforwardSNN L) (α : ℝ≥0∞)
    (ν : Fin (snn.width 0) → (ℝ →₀ ℝ)) : Fin (snn.width (Fin.last L)) → ℝ :=
  snn.paperBoundNoInnerUpTo α ν L le_rfl

theorem FeedforwardSNN.paperBoundNoInner_def {L : ℕ} (snn : FeedforwardSNN L) (α : ℝ≥0∞)
    (ν : Fin (snn.width 0) → (ℝ →₀ ℝ)) :
    snn.paperBoundNoInner α ν = snn.paperBoundNoInnerUpTo α ν L le_rfl := by rfl

/-- At endpoints `α ∈ {0, ⊤}`, `paperBoundNoInner` coincides identically with `bound 1 α`. -/
theorem FeedforwardSNN.paperBoundNoInner_eq_bound_of_zero_or_top {L : ℕ} (snn : FeedforwardSNN L)
    {α : ℝ≥0∞} (hα : α = 0 ∨ α = ⊤) (ν : Fin (snn.width 0) → (ℝ →₀ ℝ))
    (j : Fin (snn.width (Fin.last L))) :
    snn.paperBoundNoInner α ν j = snn.bound 1 α (fun i ↦ alexiewiczNorm α (ν i)) j :=
  paperBoundRec_eq_boundUpTo_of_zero_or_top snn hα _ L le_rfl j

/-- At endpoints `α ∈ {0, ⊤}`, `paperBound` equals `bound 1 α` on the inner-rounded input norms. -/
theorem FeedforwardSNN.paperBound_eq_bound_of_zero_or_top {L : ℕ} (snn : FeedforwardSNN L)
    {α : ℝ≥0∞} (hα : α = 0 ∨ α = ⊤) (ν : Fin (snn.width 0) → (ℝ →₀ ℝ))
    (j : Fin (snn.width (Fin.last L))) :
    snn.paperBound α ν j =
      snn.bound 1 α (fun i ↦ paperGamma α (alexiewiczNorm α (ν i))) j :=
  paperBoundRec_eq_boundUpTo_of_zero_or_top snn hα _ L le_rfl j

/-- At endpoints `α ∈ {0, ⊤}`, `bound 1 α ≤ paperBound α`, so Theorem 4, Eq. (28) holds. -/
theorem FeedforwardSNN.bound_le_paperBound_of_zero_or_top {L : ℕ} (snn : FeedforwardSNN L)
    {α : ℝ≥0∞} (hα : α = 0 ∨ α = ⊤) (ν : Fin (snn.width 0) → (ℝ →₀ ℝ))
    (j : Fin (snn.width (Fin.last L))) :
    snn.bound 1 α (fun i ↦ alexiewiczNorm α (ν i)) j ≤ snn.paperBound α ν j := by
  have hγ : lifLipConst α = 1 := by
    rcases hα with rfl | rfl
    · exact lifLipConst_zero
    · exact lifLipConst_top
  rw [snn.paperBound_eq_bound_of_zero_or_top hα]
  exact boundUpTo_mono snn zero_lt_one α
    (fun i ↦ by rw [paperGamma_def, hγ, one_mul]; exact Nat.le_ceil _) L le_rfl j

local instance instNeZeroVecOneOne (i : Fin (1 + 1)) :
    NeZero ((![1, 1] : Fin (1 + 1) → ℕ) i) :=
  ⟨by fin_cases i <;> decide⟩ in
/-- Counterexample to the literal `Γ_α(x) = ⌈γ(α) x⌉` composition bound in Theorem 4, Eq. (28)
at `α = 1`: on a single-layer SNN with weight `1 / 10`, both `paperBound` and `paperBoundNoInner`
equal `1`, while the perturbed SNN output difference achieves Alexiewicz norm `21 / 20 > 1`. -/
theorem FeedforwardSNN.paper_eq_SNNBound_counterexample :
    let snn : FeedforwardSNN 1 :=
      { width := ![1, 1]
        weights
          | ⟨0, _⟩ => Matrix.of ![![(1 / 10 : ℝ)]] }
    ∃ η ν : Fin (snn.width 0) → (ℝ →₀ ℝ),
      alexiewiczNorm 1 (ν 0) = 1 ∧ snn.paperBound 1 ν 0 = 1 ∧ snn.paperBoundNoInner 1 ν 0 = 1 ∧
      alexiewiczNorm 1
        (snn.eval .resetToMod 1 1 (η + ν) 0 - snn.eval .resetToMod 1 1 η 0) = 21 / 20 ∧
      (1 : ℝ) < ⨆ η' : Fin (snn.width 0) → (ℝ →₀ ℝ),
        alexiewiczNorm 1
          (snn.eval .resetToMod 1 1 (η' + ν) 0 - snn.eval .resetToMod 1 1 η' 0) := by
  intro snn
  let t₂ : ℝ := Real.log 20
  have ht2_pos : 0 < t₂ := Real.log_pos (by norm_num)
  have hkern : dampedKernel 1 (t₂ - 0) = 1 / 20 := by
    rw [sub_zero, dampedKernel_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one, one_mul,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 20), one_div]
  let ν₀ : ℝ →₀ ℝ := Finsupp.single 0 (-(1 / 2)) + Finsupp.single t₂ (-(39 / 40))
  let η₀ : ℝ →₀ ℝ := Finsupp.single 0 (401 / 40) + Finsupp.single t₂ (-20)
  let ν : Fin (snn.width 0) → (ℝ →₀ ℝ) := fun _ ↦ ν₀
  let η : Fin (snn.width 0) → (ℝ →₀ ℝ) := fun _ ↦ η₀
  have hν_norm : alexiewiczNorm 1 ν₀ = 1 := by
    rw [alexiewiczNorm_two_spikes 1 ht2_pos, hkern]; norm_num
  have hγ_lo : 2 ≤ lifLipConst 1 := two_le_lifLipConst_of_pos one_ne_zero ENNReal.one_ne_top
  have hγ_hi : lifLipConst 1 ≤ 3 := lifLipConst_le_three 1
  have hw_eq : snn.weights 0 0 0 = 1 / 10 := rfl
  have hpaper : snn.paperBound 1 ν 0 = 1 := by
    rw [FeedforwardSNN.paperBound_def, FeedforwardSNN.paperBoundUpTo_succ]
    dsimp only
    have hs := sum_fin_one
      (show snn.width (⟨0, by decide⟩ : Fin 1).castSucc = 1 from rfl)
      (fun j ↦ |snn.weights ⟨0, by decide⟩ 0 j| * snn.paperBoundUpTo 1 ν 0 (by omega) j)
    rw [hs, FeedforwardSNN.paperBoundUpTo_zero]
    change paperGamma 1 (|snn.weights 0 0 0| * paperGamma 1 (alexiewiczNorm 1 (ν 0))) = 1
    rw [paperGamma_def, paperGamma_def, show ν 0 = ν₀ from rfl, hν_norm, mul_one, hw_eq,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    have hcl : (Nat.ceil (lifLipConst 1) : ℝ) ≤ 3 := by
      exact_mod_cast Nat.ceil_le.mpr (by exact_mod_cast hγ_hi)
    have hcg : (2 : ℝ) ≤ (Nat.ceil (lifLipConst 1) : ℝ) := le_trans hγ_lo (Nat.le_ceil _)
    exact_mod_cast ceil_eq_succ (n := 0) (by nlinarith) (by nlinarith)
  have hpaperNo : snn.paperBoundNoInner 1 ν 0 = 1 := by
    rw [FeedforwardSNN.paperBoundNoInner_def, FeedforwardSNN.paperBoundNoInnerUpTo_succ]
    dsimp only
    have hs := sum_fin_one
      (show snn.width (⟨0, by decide⟩ : Fin 1).castSucc = 1 from rfl)
      (fun j ↦ |snn.weights ⟨0, by decide⟩ 0 j| * snn.paperBoundNoInnerUpTo 1 ν 0 (by omega) j)
    rw [hs, FeedforwardSNN.paperBoundNoInnerUpTo_zero]
    change paperGamma 1 (|snn.weights 0 0 0| * alexiewiczNorm 1 (ν 0)) = 1
    rw [paperGamma_def, show ν 0 = ν₀ from rfl, hν_norm, mul_one, hw_eq,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    exact_mod_cast ceil_eq_succ (n := 0) (by linarith) (by linarith)
  have heval_eta : snn.eval .resetToMod 1 1 η 0 = Finsupp.single 0 1 + Finsupp.single t₂ (-1) := by
    rw [FeedforwardSNN.eval_def, FeedforwardSNN.evalUpTo_succ, FeedforwardSNN.evalUpTo_zero,
      FeedforwardSNN.evalLayer_apply]
    have hs := sum_fin_one
      (show snn.width (⟨0, by decide⟩ : Fin 1).castSucc = 1 from rfl)
      (fun j ↦ snn.weights ⟨0, by decide⟩ 0 j • η j)
    rw [hs]
    change lif .resetToMod 1 1 (snn.weights 0 0 0 • η 0) = _
    rw [hw_eq, show η 0 = η₀ from rfl]
    have hsmul : (1 / 10 : ℝ) • η₀ = Finsupp.single 0 (401 / 400) + Finsupp.single t₂ (-2) := by
      dsimp only [η₀]; rw [smul_add, Finsupp.smul_single', Finsupp.smul_single']; norm_num
    rw [hsmul]
    have h := lif_two_spikes (ϑ := 1) 1 (a := 401 / 400) (b := -2) ht2_pos
      (by norm_num) (by norm_num)
    dsimp only at h
    rw [h, fireSpike_one_int (n := 1) (by norm_num) (by norm_num) (by norm_num)]
    dsimp only; rw [hkern, fireSpike_one_neg_int (n := 1) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have heval_sum : snn.eval .resetToMod 1 1 (η + ν) 0 = Finsupp.single t₂ (-2) := by
    rw [FeedforwardSNN.eval_def, FeedforwardSNN.evalUpTo_succ, FeedforwardSNN.evalUpTo_zero,
      FeedforwardSNN.evalLayer_apply]
    have hs := sum_fin_one
      (show snn.width (⟨0, by decide⟩ : Fin 1).castSucc = 1 from rfl)
      (fun j ↦ snn.weights ⟨0, by decide⟩ 0 j • (η + ν) j)
    rw [hs]
    change lif .resetToMod 1 1 (snn.weights 0 0 0 • (η 0 + ν 0)) = _
    rw [hw_eq, show η 0 = η₀ from rfl, show ν 0 = ν₀ from rfl]
    have hsmul : (1 / 10 : ℝ) • (η₀ + ν₀) =
        Finsupp.single 0 (381 / 400) + Finsupp.single t₂ (-(839 / 400)) := by
      dsimp only [η₀, ν₀]
      rw [add_add_add_comm, ← Finsupp.single_add, ← Finsupp.single_add, smul_add,
        Finsupp.smul_single', Finsupp.smul_single']; norm_num
    rw [hsmul]
    have h := lif_two_spikes (ϑ := 1) 1 (a := 381 / 400) (b := -(839 / 400)) ht2_pos
      (by norm_num) (by norm_num)
    dsimp only at h
    rw [h, fireSpike_one_int (n := 0) (by norm_num) (by norm_num) (by norm_num)]
    dsimp only; rw [hkern, fireSpike_one_neg_int (n := 2) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hdiff_norm :
      alexiewiczNorm 1 (snn.eval .resetToMod 1 1 (η + ν) 0 - snn.eval .resetToMod 1 1 η 0) =
        21 / 20 := by
    have hdiff : snn.eval .resetToMod 1 1 (η + ν) 0 - snn.eval .resetToMod 1 1 η 0 =
        Finsupp.single 0 (-1) + Finsupp.single t₂ (-1) := by
      rw [heval_sum, heval_eta]
      ext u; simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> ring
    rw [hdiff, alexiewiczNorm_two_spikes 1 ht2_pos, hkern]; norm_num
  have hbdd : BddAbove (Set.range fun η' : Fin (snn.width 0) → (ℝ →₀ ℝ) ↦
      alexiewiczNorm 1 (snn.eval .resetToMod 1 1 (η' + ν) 0 - snn.eval .resetToMod 1 1 η' 0)) :=
    ⟨snn.bound 1 1 (fun i ↦ alexiewiczNorm 1 (ν i)) 0,
      by rintro _ ⟨η', rfl⟩; exact snn.lipschitz_bound zero_lt_one 1 η' ν 0⟩
  exact ⟨η, ν, hν_norm, hpaper, hpaperNo, hdiff_norm,
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 21 / 20) (hdiff_norm ▸ le_ciSup hbdd η)⟩

/-! ### Three-Layer Network Witness -/

/-- Concrete three-layer feedforward SNN with widths `(2, 2, 3, 1)` and weight matrices
matching Eq. (39) (`AlexSNN.tex:999-1018`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def threeLayerSNN : FeedforwardSNN 3 where
  width := ![2, 2, 3, 1]
  weights
    | ⟨0, _⟩ => Matrix.of ![![1, 1], ![1, 2]]
    | ⟨1, _⟩ => Matrix.of ![![1 / 2, 0], ![1 / 2, 1 / 2], ![0, -(1 / 2)]]
    | ⟨2, _⟩ => Matrix.of ![![1, 1, 1]]

@[simp]
theorem threeLayerSNN_width : threeLayerSNN.width = ![2, 2, 3, 1] := by rfl

local instance instNeZeroThreeLayerWidthLast :
    NeZero (threeLayerSNN.width (Fin.last 3)) :=
  ⟨by decide⟩ in
/-- Unconditional witness verifying the dimensions, weight matrices, non-trivial three-layer
forward evaluation, and global Lipschitz-style bound for `threeLayerSNN`. -/
theorem FeedforwardSNN.witness_threeLayer_eq_SNNexp (α : ℝ≥0∞) :
    threeLayerSNN.width 0 = 2 ∧ threeLayerSNN.width 1 = 2 ∧ threeLayerSNN.width 2 = 3 ∧
    threeLayerSNN.width 3 = 1 ∧
    threeLayerSNN.weights 0 = Matrix.of ![![(1 : ℝ), 1], ![1, 2]] ∧
    threeLayerSNN.weights 1 =
      Matrix.of ![![(1 / 2 : ℝ), 0], ![1 / 2, 1 / 2], ![0, -(1 / 2)]] ∧
    threeLayerSNN.weights 2 = Matrix.of ![![(1 : ℝ), 1, 1]] ∧
    let η : Fin (threeLayerSNN.width 0) → (ℝ →₀ ℝ) :=
      ![Finsupp.single 0 2, Finsupp.single 0 1]
    let ν : Fin (threeLayerSNN.width 0) → (ℝ →₀ ℝ) :=
      ![Finsupp.single 0 1, Finsupp.single 0 1]
    threeLayerSNN.eval .resetToMod 1 α η 0 = Finsupp.single 0 2 ∧
    threeLayerSNN.eval .resetToMod 1 α (η + ν) 0 = Finsupp.single 0 5 ∧
    alexiewiczNorm α
      (threeLayerSNN.eval .resetToMod 1 α (η + ν) 0 -
        threeLayerSNN.eval .resetToMod 1 α η 0) = 3 ∧
    threeLayerSNN.bound 1 0 (fun i ↦ alexiewiczNorm 0 (ν i)) 0 = 6 ∧
    alexiewiczNorm α
      (threeLayerSNN.eval .resetToMod 1 α (η + ν) 0 -
        threeLayerSNN.eval .resetToMod 1 α η 0) ≤
      threeLayerSNN.bound 1 α (fun i ↦ alexiewiczNorm α (ν i)) 0 := by
  have hsingle : ∀ a : ℝ, lif .resetToMod 1 α (Finsupp.single 0 a) =
      Finsupp.single 0 (Real.truncZero a : ℝ) := fun a ↦ by
    rw [lif_single .resetToMod zero_lt_one α 0 a, fireSpike_resetToMod_eq zero_lt_one, div_one,
      mul_one]
  have hlin2 : ∀ (c₁ c₂ a₁ a₂ : ℝ),
      c₁ • Finsupp.single (0 : ℝ) a₁ + c₂ • Finsupp.single (0 : ℝ) a₂ =
        Finsupp.single 0 (c₁ * a₁ + c₂ * a₂) := fun c₁ c₂ a₁ a₂ ↦ by
    rw [Finsupp.smul_single', Finsupp.smul_single', ← Finsupp.single_add]
  have hlin3 : ∀ (c₁ c₂ c₃ a₁ a₂ a₃ : ℝ),
      c₁ • Finsupp.single (0 : ℝ) a₁ + c₂ • Finsupp.single (0 : ℝ) a₂ +
          c₃ • Finsupp.single (0 : ℝ) a₃ =
        Finsupp.single 0 (c₁ * a₁ + c₂ * a₂ + c₃ * a₃) := fun c₁ c₂ c₃ a₁ a₂ a₃ ↦ by
    rw [hlin2, Finsupp.smul_single', ← Finsupp.single_add]
  let η : Fin (threeLayerSNN.width 0) → (ℝ →₀ ℝ) := ![Finsupp.single 0 2, Finsupp.single 0 1]
  let ν : Fin (threeLayerSNN.width 0) → (ℝ →₀ ℝ) := ![Finsupp.single 0 1, Finsupp.single 0 1]
  have ht32 : Real.truncZero (3 / 2 : ℝ) = 1 :=
    truncZero_eq_int (n := 1) (by norm_num) (by norm_num) (by norm_num)
  have ht72 : Real.truncZero (7 / 2 : ℝ) = 3 :=
    truncZero_eq_int (n := 3) (by norm_num) (by norm_num) (by norm_num)
  have ht52 : Real.truncZero (5 / 2 : ℝ) = 2 :=
    truncZero_eq_int (n := 2) (by norm_num) (by norm_num) (by norm_num)
  have htn72 : Real.truncZero (-(7 / 2) : ℝ) = -3 :=
    truncZero_eq_neg_int (n := 3) (by norm_num) (by norm_num) (by norm_num)
  have ht_int : ∀ n : ℤ, Real.truncZero (n : ℝ) = n := Real.truncZero_intCast
  have hL0 : ∀ (x₀ : Fin (threeLayerSNN.width (⟨0, by decide⟩ : Fin 3).castSucc) → (ℝ →₀ ℝ))
      (a₀ a₁ : ℝ),
      x₀ ⟨0, by decide⟩ = Finsupp.single 0 a₀ →
      x₀ ⟨1, by decide⟩ = Finsupp.single 0 a₁ →
      threeLayerSNN.evalLayer .resetToMod 1 α ⟨0, by decide⟩ x₀ ⟨0, by decide⟩ =
          Finsupp.single 0 (Real.truncZero (a₀ + a₁) : ℝ) ∧
        threeLayerSNN.evalLayer .resetToMod 1 α ⟨0, by decide⟩ x₀ ⟨1, by decide⟩ =
          Finsupp.single 0 (Real.truncZero (a₀ + 2 * a₁) : ℝ) := by
    intro x₀ a₀ a₁ h0 h1
    constructor
    · rw [FeedforwardSNN.evalLayer_apply]
      have hs := sum_fin_two
        (show threeLayerSNN.width (⟨0, by decide⟩ : Fin 3).castSucc = 2 from rfl)
        (fun j ↦ threeLayerSNN.weights ⟨0, by decide⟩ ⟨0, by decide⟩ j • x₀ j)
      have hw0 : threeLayerSNN.weights ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := rfl
      have hw1 : threeLayerSNN.weights ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := rfl
      rw [hs, hw0, hw1, h0, h1, hlin2, hsingle]; ring_nf
    · rw [FeedforwardSNN.evalLayer_apply]
      have hs := sum_fin_two
        (show threeLayerSNN.width (⟨0, by decide⟩ : Fin 3).castSucc = 2 from rfl)
        (fun j ↦ threeLayerSNN.weights ⟨0, by decide⟩ ⟨1, by decide⟩ j • x₀ j)
      have hw0 : threeLayerSNN.weights ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 := rfl
      have hw1 : threeLayerSNN.weights ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ = 2 := rfl
      rw [hs, hw0, hw1, h0, h1, hlin2, hsingle]; ring_nf
  have hL1 : ∀ (x₁ : Fin (threeLayerSNN.width (⟨1, by decide⟩ : Fin 3).castSucc) → (ℝ →₀ ℝ))
      (a₀ a₁ : ℝ),
      x₁ ⟨0, by decide⟩ = Finsupp.single 0 a₀ →
      x₁ ⟨1, by decide⟩ = Finsupp.single 0 a₁ →
      threeLayerSNN.evalLayer .resetToMod 1 α ⟨1, by decide⟩ x₁ ⟨0, by decide⟩ =
          Finsupp.single 0 (Real.truncZero ((1 / 2 : ℝ) * a₀) : ℝ) ∧
        threeLayerSNN.evalLayer .resetToMod 1 α ⟨1, by decide⟩ x₁ ⟨1, by decide⟩ =
          Finsupp.single 0 (Real.truncZero ((1 / 2 : ℝ) * a₀ + (1 / 2 : ℝ) * a₁) : ℝ) ∧
        threeLayerSNN.evalLayer .resetToMod 1 α ⟨1, by decide⟩ x₁ ⟨2, by decide⟩ =
          Finsupp.single 0 (Real.truncZero (-(1 / 2 : ℝ) * a₁) : ℝ) := by
    intro x₁ a₀ a₁ h0 h1
    refine ⟨?_, ?_, ?_⟩
    · rw [FeedforwardSNN.evalLayer_apply]
      have hs := sum_fin_two
        (show threeLayerSNN.width (⟨1, by decide⟩ : Fin 3).castSucc = 2 from rfl)
        (fun j ↦ threeLayerSNN.weights ⟨1, by decide⟩ ⟨0, by decide⟩ j • x₁ j)
      have hw0 : threeLayerSNN.weights ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 / 2 := rfl
      have hw1 : threeLayerSNN.weights ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := rfl
      rw [hs, hw0, hw1, h0, h1, hlin2, hsingle]; ring_nf
    · rw [FeedforwardSNN.evalLayer_apply]
      have hs := sum_fin_two
        (show threeLayerSNN.width (⟨1, by decide⟩ : Fin 3).castSucc = 2 from rfl)
        (fun j ↦ threeLayerSNN.weights ⟨1, by decide⟩ ⟨1, by decide⟩ j • x₁ j)
      have hw0 : threeLayerSNN.weights ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 / 2 := rfl
      have hw1 : threeLayerSNN.weights ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 / 2 := rfl
      rw [hs, hw0, hw1, h0, h1, hlin2, hsingle]
    · rw [FeedforwardSNN.evalLayer_apply]
      have hs := sum_fin_two
        (show threeLayerSNN.width (⟨1, by decide⟩ : Fin 3).castSucc = 2 from rfl)
        (fun j ↦ threeLayerSNN.weights ⟨1, by decide⟩ ⟨2, by decide⟩ j • x₁ j)
      have hw0 : threeLayerSNN.weights ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ = 0 := rfl
      have hw1 : threeLayerSNN.weights ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ = -(1 / 2) :=
        rfl
      rw [hs, hw0, hw1, h0, h1, hlin2, hsingle]; ring_nf
  have hL2 : ∀ (x₂ : Fin (threeLayerSNN.width (⟨2, by decide⟩ : Fin 3).castSucc) → (ℝ →₀ ℝ))
      (a₀ a₁ a₂ : ℝ),
      x₂ ⟨0, by decide⟩ = Finsupp.single 0 a₀ →
      x₂ ⟨1, by decide⟩ = Finsupp.single 0 a₁ →
      x₂ ⟨2, by decide⟩ = Finsupp.single 0 a₂ →
      threeLayerSNN.evalLayer .resetToMod 1 α ⟨2, by decide⟩ x₂ ⟨0, by decide⟩ =
        Finsupp.single 0 (Real.truncZero (a₀ + a₁ + a₂) : ℝ) := by
    intro x₂ a₀ a₁ a₂ h0 h1 h2
    rw [FeedforwardSNN.evalLayer_apply]
    have hs := sum_fin_three
      (show threeLayerSNN.width (⟨2, by decide⟩ : Fin 3).castSucc = 3 from rfl)
      (fun j ↦ threeLayerSNN.weights ⟨2, by decide⟩ ⟨0, by decide⟩ j • x₂ j)
    have hw0 : threeLayerSNN.weights ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := rfl
    have hw1 : threeLayerSNN.weights ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := rfl
    have hw2 : threeLayerSNN.weights ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ = 1 := rfl
    rw [hs, hw0, hw1, hw2, h0, h1, h2, hlin3, hsingle]; ring_nf
  have heval_eta : threeLayerSNN.eval .resetToMod 1 α η 0 = Finsupp.single 0 2 := by
    rw [FeedforwardSNN.eval_def, FeedforwardSNN.evalUpTo_succ, FeedforwardSNN.evalUpTo_succ,
      FeedforwardSNN.evalUpTo_succ, FeedforwardSNN.evalUpTo_zero]
    obtain ⟨h00, h01⟩ := hL0 η 2 1 rfl rfl
    rw [show (2 + 1 : ℝ) = ((3 : ℤ) : ℝ) by norm_num, ht_int 3,
      show ((3 : ℤ) : ℝ) = 3 by norm_num] at h00
    rw [show (2 + 2 * 1 : ℝ) = ((4 : ℤ) : ℝ) by norm_num, ht_int 4,
      show ((4 : ℤ) : ℝ) = 4 by norm_num] at h01
    obtain ⟨h10, h11, h12⟩ := hL1 _ 3 4 h00 h01
    rw [show ((1 / 2 : ℝ) * 3 : ℝ) = 3 / 2 by norm_num, ht32,
      show ((1 : ℤ) : ℝ) = 1 by norm_num] at h10
    rw [show ((1 / 2 : ℝ) * 3 + (1 / 2 : ℝ) * 4 : ℝ) = 7 / 2 by norm_num, ht72,
      show ((3 : ℤ) : ℝ) = 3 by norm_num] at h11
    rw [show (-(1 / 2 : ℝ) * 4 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, ht_int (-2),
      show ((-2 : ℤ) : ℝ) = -2 by norm_num] at h12
    have h20 := hL2 _ 1 3 (-2) h10 h11 h12
    rw [show ((1 : ℝ) + 3 + -2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, ht_int 2,
      show ((2 : ℤ) : ℝ) = 2 by norm_num] at h20
    exact h20
  have heval_sum : threeLayerSNN.eval .resetToMod 1 α (η + ν) 0 = Finsupp.single 0 5 := by
    rw [FeedforwardSNN.eval_def, FeedforwardSNN.evalUpTo_succ, FeedforwardSNN.evalUpTo_succ,
      FeedforwardSNN.evalUpTo_succ, FeedforwardSNN.evalUpTo_zero]
    have hadd0 : (η + ν) ⟨0, by decide⟩ = Finsupp.single 0 3 := by
      rw [Pi.add_apply]; change Finsupp.single 0 2 + Finsupp.single 0 1 = _
      rw [← Finsupp.single_add]; norm_num
    have hadd1 : (η + ν) ⟨1, by decide⟩ = Finsupp.single 0 2 := by
      rw [Pi.add_apply]; change Finsupp.single 0 1 + Finsupp.single 0 1 = _
      rw [← Finsupp.single_add]; norm_num
    obtain ⟨h00, h01⟩ := hL0 (η + ν) 3 2 hadd0 hadd1
    rw [show (3 + 2 : ℝ) = ((5 : ℤ) : ℝ) by norm_num, ht_int 5,
      show ((5 : ℤ) : ℝ) = 5 by norm_num] at h00
    rw [show (3 + 2 * 2 : ℝ) = ((7 : ℤ) : ℝ) by norm_num, ht_int 7,
      show ((7 : ℤ) : ℝ) = 7 by norm_num] at h01
    obtain ⟨h10, h11, h12⟩ := hL1 _ 5 7 h00 h01
    rw [show ((1 / 2 : ℝ) * 5 : ℝ) = 5 / 2 by norm_num, ht52,
      show ((2 : ℤ) : ℝ) = 2 by norm_num] at h10
    rw [show ((1 / 2 : ℝ) * 5 + (1 / 2 : ℝ) * 7 : ℝ) = ((6 : ℤ) : ℝ) by norm_num, ht_int 6,
      show ((6 : ℤ) : ℝ) = 6 by norm_num] at h11
    rw [show (-(1 / 2 : ℝ) * 7 : ℝ) = -(7 / 2) by norm_num, htn72,
      show ((-3 : ℤ) : ℝ) = -3 by norm_num] at h12
    have h20 := hL2 _ 2 6 (-3) h10 h11 h12
    rw [show ((2 : ℝ) + 6 + -3 : ℝ) = ((5 : ℤ) : ℝ) by norm_num, ht_int 5,
      show ((5 : ℤ) : ℝ) = 5 by norm_num] at h20
    exact h20
  have hdiff : alexiewiczNorm α
      (threeLayerSNN.eval .resetToMod 1 α (η + ν) 0 -
        threeLayerSNN.eval .resetToMod 1 α η 0) = 3 := by
    have hsub : threeLayerSNN.eval .resetToMod 1 α (η + ν) 0 -
        threeLayerSNN.eval .resetToMod 1 α η 0 = Finsupp.single 0 3 := by
      rw [heval_sum, heval_eta]
      ext u; simp [Finsupp.single_apply]; split_ifs <;> norm_num
    rw [hsub, alexiewiczNorm_single]; norm_num
  have hbound0 : threeLayerSNN.bound 1 0 (fun i ↦ alexiewiczNorm 0 (ν i)) 0 = 6 := by
    rw [FeedforwardSNN.bound_def, FeedforwardSNN.boundUpTo_succ, FeedforwardSNN.boundUpTo_succ,
      FeedforwardSNN.boundUpTo_succ, FeedforwardSNN.boundUpTo_zero]
    have hB0 :
        threeLayerSNN.boundLayer 1 0 ⟨0, by decide⟩ (fun i ↦ alexiewiczNorm 0 (ν i)) ⟨0,
          by decide⟩ =
            2 ∧
          threeLayerSNN.boundLayer 1 0 ⟨0, by decide⟩ (fun i ↦ alexiewiczNorm 0 (ν i)) ⟨1,
            by decide⟩ =
            3 := by
      constructor
      · rw [FeedforwardSNN.boundLayer_apply, lifLipConst_zero, one_mul, div_one, mul_one]
        have hs := sum_fin_two
          (show threeLayerSNN.width (⟨0, by decide⟩ : Fin 3).castSucc = 2 from rfl)
          (fun j ↦ |threeLayerSNN.weights ⟨0, by decide⟩ ⟨0, by decide⟩ j| *
            alexiewiczNorm 0 (ν j))
        rw [hs]
        have hw0 : threeLayerSNN.weights ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := rfl
        have hw1 : threeLayerSNN.weights ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := rfl
        have hν0 : alexiewiczNorm 0 (ν ⟨0, by decide⟩) = 1 := by
          change alexiewiczNorm 0 (Finsupp.single 0 1) = 1
          rw [alexiewiczNorm_single, abs_one]
        have hν1 : alexiewiczNorm 0 (ν ⟨1, by decide⟩) = 1 := by
          change alexiewiczNorm 0 (Finsupp.single 0 1) = 1
          rw [alexiewiczNorm_single, abs_one]
        rw [hw0, hw1, hν0, hν1]
        have hce : |(1 : ℝ)| * 1 + |(1 : ℝ)| * 1 = ((2 : ℕ) : ℝ) := by norm_num
        rw [hce, Nat.ceil_natCast]; norm_num
      · rw [FeedforwardSNN.boundLayer_apply, lifLipConst_zero, one_mul, div_one, mul_one]
        have hs := sum_fin_two
          (show threeLayerSNN.width (⟨0, by decide⟩ : Fin 3).castSucc = 2 from rfl)
          (fun j ↦ |threeLayerSNN.weights ⟨0, by decide⟩ ⟨1, by decide⟩ j| *
            alexiewiczNorm 0 (ν j))
        rw [hs]
        have hw0 : threeLayerSNN.weights ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 := rfl
        have hw1 : threeLayerSNN.weights ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ = 2 := rfl
        have hν0 : alexiewiczNorm 0 (ν ⟨0, by decide⟩) = 1 := by
          change alexiewiczNorm 0 (Finsupp.single 0 1) = 1
          rw [alexiewiczNorm_single, abs_one]
        have hν1 : alexiewiczNorm 0 (ν ⟨1, by decide⟩) = 1 := by
          change alexiewiczNorm 0 (Finsupp.single 0 1) = 1
          rw [alexiewiczNorm_single, abs_one]
        rw [hw0, hw1, hν0, hν1]
        have hce : |(1 : ℝ)| * 1 + |(2 : ℝ)| * 1 = ((3 : ℕ) : ℝ) := by norm_num
        rw [hce, Nat.ceil_natCast]; norm_num
    have hB1 : ∀ (v : Fin (threeLayerSNN.width (⟨1, by decide⟩ : Fin 3).castSucc) → ℝ),
        v ⟨0, by decide⟩ = 2 → v ⟨1, by decide⟩ = 3 →
        threeLayerSNN.boundLayer 1 0 ⟨1, by decide⟩ v ⟨0, by decide⟩ = 1 ∧
          threeLayerSNN.boundLayer 1 0 ⟨1, by decide⟩ v ⟨1, by decide⟩ = 3 ∧
          threeLayerSNN.boundLayer 1 0 ⟨1, by decide⟩ v ⟨2, by decide⟩ = 2 := by
      intro v hv0 hv1
      refine ⟨?_, ?_, ?_⟩
      · rw [FeedforwardSNN.boundLayer_apply, lifLipConst_zero, one_mul, div_one, mul_one]
        have hs := sum_fin_two
          (show threeLayerSNN.width (⟨1, by decide⟩ : Fin 3).castSucc = 2 from rfl)
          (fun j ↦ |threeLayerSNN.weights ⟨1, by decide⟩ ⟨0, by decide⟩ j| * v j)
        rw [hs, hv0, hv1]
        have hw0 : threeLayerSNN.weights ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 / 2 :=
          rfl
        have hw1 : threeLayerSNN.weights ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := rfl
        rw [hw0, hw1]
        have hce : |(1 / 2 : ℝ)| * 2 + |(0 : ℝ)| * 3 = ((1 : ℕ) : ℝ) := by norm_num
        rw [hce, Nat.ceil_natCast]; norm_num
      · rw [FeedforwardSNN.boundLayer_apply, lifLipConst_zero, one_mul, div_one, mul_one]
        have hs := sum_fin_two
          (show threeLayerSNN.width (⟨1, by decide⟩ : Fin 3).castSucc = 2 from rfl)
          (fun j ↦ |threeLayerSNN.weights ⟨1, by decide⟩ ⟨1, by decide⟩ j| * v j)
        rw [hs, hv0, hv1]
        have hw0 : threeLayerSNN.weights ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 / 2 :=
          rfl
        have hw1 : threeLayerSNN.weights ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 / 2 :=
          rfl
        rw [hw0, hw1]
        have hc1 : Nat.ceil ((|(1 / 2 : ℝ)| * 2 + |(1 / 2 : ℝ)| * 3 : ℝ)) = 3 :=
          ceil_eq_succ (n := 2) (by norm_num) (by norm_num)
        exact_mod_cast hc1
      · rw [FeedforwardSNN.boundLayer_apply, lifLipConst_zero, one_mul, div_one, mul_one]
        have hs := sum_fin_two
          (show threeLayerSNN.width (⟨1, by decide⟩ : Fin 3).castSucc = 2 from rfl)
          (fun j ↦ |threeLayerSNN.weights ⟨1, by decide⟩ ⟨2, by decide⟩ j| * v j)
        rw [hs, hv0, hv1]
        have hw0 : threeLayerSNN.weights ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ = 0 := rfl
        have hw1 : threeLayerSNN.weights ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ = -(1 / 2) :=
          rfl
        rw [hw0, hw1]
        have hc2 : Nat.ceil ((|(0 : ℝ)| * 2 + |(-(1 / 2 : ℝ))| * 3 : ℝ)) = 2 :=
          ceil_eq_succ (n := 1) (by norm_num) (by norm_num)
        exact_mod_cast hc2
    have hB2 : ∀ (v : Fin (threeLayerSNN.width (⟨2, by decide⟩ : Fin 3).castSucc) → ℝ),
        v ⟨0, by decide⟩ = 1 → v ⟨1, by decide⟩ = 3 → v ⟨2, by decide⟩ = 2 →
        threeLayerSNN.boundLayer 1 0 ⟨2, by decide⟩ v ⟨0, by decide⟩ = 6 := by
      intro v hv0 hv1 hv2
      rw [FeedforwardSNN.boundLayer_apply, lifLipConst_zero, one_mul, div_one, mul_one]
      have hs := sum_fin_three
        (show threeLayerSNN.width (⟨2, by decide⟩ : Fin 3).castSucc = 3 from rfl)
        (fun j ↦ |threeLayerSNN.weights ⟨2, by decide⟩ ⟨0, by decide⟩ j| * v j)
      rw [hs, hv0, hv1, hv2]
      have hw0 : threeLayerSNN.weights ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := rfl
      have hw1 : threeLayerSNN.weights ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := rfl
      have hw2 : threeLayerSNN.weights ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ = 1 := rfl
      rw [hw0, hw1, hw2]
      have hce : |(1 : ℝ)| * 1 + |(1 : ℝ)| * 3 + |(1 : ℝ)| * 2 = ((6 : ℕ) : ℝ) := by norm_num
      rw [hce, Nat.ceil_natCast]
      norm_cast
    obtain ⟨hb10, hb11, hb12⟩ := hB1 _ hB0.1 hB0.2
    exact hB2 _ hb10 hb11 hb12
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, heval_eta, heval_sum, hdiff, hbound0,
    threeLayerSNN.lipschitz_bound zero_lt_one α η ν 0⟩

end Papers.arxiv_2305_05772
