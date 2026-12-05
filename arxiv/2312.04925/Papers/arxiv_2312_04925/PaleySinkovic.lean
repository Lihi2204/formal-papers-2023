module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Kwan and Yuval Wigderson, "The
   inertia bound is far from tight", arXiv:2312.04925 (v3), https://arxiv.org/abs/2312.04925v3.
   Original paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.QuantumIndependence
public import Mathlib.Data.ZMod.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Paley Graph on 17 Vertices and Sinkovic's Inertia Counterexample

This module formalizes Sinkovic's theorem (`thm:sinkovic`) that the 17-vertex Paley graph
`SimpleGraph.paley17` has independence number `3` (`SimpleGraph.paley17_indepNum`), while every
real symmetric weighted adjacency matrix `A ∈ SimpleGraph.paley17.weightedAdjSet` has at least `4`
non-negative eigenvalues (`SimpleGraph.four_le_nonnegInertia_paley17`).

## Main declarations

* `SimpleGraph.paley17`, `SimpleGraph.paley17_def`, `SimpleGraph.paley17_adj`,
  `SimpleGraph.instDecidableRelPaley17Adj`: the 17-vertex Paley graph on `ZMod 17`.
* `SimpleGraph.paley17_indepNum`: proof that `paley17.indepNum = 3`.
* `SimpleGraph.four_le_nonnegInertia_paley17`: proof that every real symmetric weighted adjacency
  matrix of `paley17` has `4 ≤ nonnegInertia`.

## Source correspondence

From `main.tex`:

- `\label{thm:sinkovic}`: `SimpleGraph.paley17`, `SimpleGraph.paley17_indepNum`,
  `SimpleGraph.four_le_nonnegInertia_paley17`.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_2312_04925

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Definition and Basic API for `paley17` -/

/-- The Paley graph on 17 vertices (`ZMod 17`): distinct vertices `u ≠ v` are adjacent iff
`u - v` is a square in `ZMod 17`. -/
def paley17 : SimpleGraph (ZMod 17) where
  Adj u v := u ≠ v ∧ IsSquare (u - v)
  symm := ⟨fun u v ⟨hne, r, hr⟩ ↦ ⟨hne.symm, 4 * r, by
    have hneg : (-1 : ZMod 17) = 4 * 4 := by decide
    calc v - u = (-1) * (u - v) := by ring
      _ = (4 * 4) * (r * r) := by rw [hneg, hr]
      _ = (4 * r) * (4 * r) := by ring⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.paley17`. -/
theorem paley17_def :
    paley17 =
      { Adj := fun u v ↦ u ≠ v ∧ IsSquare (u - v)
        symm := ⟨fun u v ⟨hne, r, hr⟩ ↦ ⟨hne.symm, 4 * r, by
          have hneg : (-1 : ZMod 17) = 4 * 4 := by decide
          calc v - u = (-1) * (u - v) := by ring
            _ = (4 * 4) * (r * r) := by rw [hneg, hr]
            _ = (4 * r) * (4 * r) := by ring⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization in `SimpleGraph.paley17`. -/
@[simp, grind =]
theorem paley17_adj {u v : ZMod 17} :
    paley17.Adj u v ↔ u ≠ v ∧ IsSquare (u - v) :=
  Iff.rfl

private lemma isSquare_zmod17_iff_exists (x : ZMod 17) :
    IsSquare x ↔ ∃ y : ZMod 17, y * y = x :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩

private instance instDecidableIsSquareZMod17 (x : ZMod 17) : Decidable (IsSquare x) :=
  decidable_of_iff (∃ y : ZMod 17, y * y = x) (isSquare_zmod17_iff_exists x).symm

/-- Decidable adjacency instance for `SimpleGraph.paley17`. -/
instance instDecidableRelPaley17Adj : DecidableRel paley17.Adj := fun u v ↦ by
  rw [paley17_adj]; infer_instance

/-! ### 2. Independence Number `α(paley17) = 3` -/

private lemma zmod17_exists_inv :
    ∀ a : ZMod 17, a ≠ 0 → ∃ b : ZMod 17, b * a = 1 := by
  decide

private lemma paley17_nonSquare_mul_three :
    ∀ z : ZMod 17, z ≠ 0 → ¬ IsSquare z → ∃ r : ZMod 17, r * r * z = 3 := by
  decide

private lemma paley17_isIndepSet_zero_three_six :
    paley17.IsIndepSet (({0, 3, 6} : Finset (ZMod 17)) : Set (ZMod 17)) := by
  have h : ∀ x ∈ ({0, 3, 6} : Finset (ZMod 17)),
      ∀ y ∈ ({0, 3, 6} : Finset (ZMod 17)), x ≠ y → ¬ paley17.Adj x y := by decide
  exact fun x hx y hy hxy ↦ h x hx y hy hxy

private lemma paley17_avoid_zero_three :
    ∀ y : ZMod 17, y ≠ 0 → y ≠ 3 → ¬ paley17.Adj 0 y → ¬ paley17.Adj 3 y →
      y = 6 ∨ y = 10 ∨ y = 14 := by
  decide

private lemma paley17_triangle_six_ten_fourteen :
    paley17.Adj 6 10 ∧ paley17.Adj 6 14 ∧ paley17.Adj 10 14 := by decide

/-- The independence number of the 17-vertex Paley graph is `3`. -/
theorem paley17_indepNum : paley17.indepNum = 3 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := paley17.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    by_contra! hgt
    have h4 : 4 ≤ s.card := hgt
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hcard_er : 3 ≤ (s.erase x₀).card := by
      rw [Finset.card_erase_of_mem hx₀]; omega
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase x₀).card)
    have hx₁_ne : x₁ ≠ x₀ := (Finset.mem_erase.mp hx₁).1
    have hx₁_mem : x₁ ∈ s := (Finset.mem_erase.mp hx₁).2
    have hna : ¬ paley17.Adj x₁ x₀ := hs.isIndepSet hx₁_mem hx₀ hx₁_ne
    have hnsq : ¬ IsSquare (x₁ - x₀) := fun hsq ↦ hna ⟨hx₁_ne, hsq⟩
    have hne0 : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx₁_ne
    obtain ⟨r, hrz⟩ := paley17_nonSquare_mul_three (x₁ - x₀) hne0 hnsq
    let c : ZMod 17 := r * r
    have hcz : c * (x₁ - x₀) = 3 := hrz
    have hc0 : c ≠ 0 := fun h0 ↦ by
      have h30 : (3 : ZMod 17) = 0 := by rw [← hcz, h0, zero_mul]
      exact (by decide : (3 : ZMod 17) ≠ 0) h30
    have hr0 : r ≠ 0 := fun h0 ↦ hc0 (by simp [c, h0])
    obtain ⟨d, hdc⟩ := zmod17_exists_inv c hc0
    obtain ⟨r', hrr'⟩ := zmod17_exists_inv r hr0
    let f : ZMod 17 → ZMod 17 := fun x ↦ c * (x - x₀)
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      change c * (a - x₀) = c * (b - x₀) at hab
      have hsub : a - x₀ = b - x₀ := by
        calc a - x₀ = (d * c) * (a - x₀) := by rw [hdc, one_mul]
          _ = d * (c * (a - x₀)) := by ring
          _ = d * (c * (b - x₀)) := by rw [hab]
          _ = (d * c) * (b - x₀) := by ring
          _ = b - x₀ := by rw [hdc, one_mul]
      exact sub_left_inj.mp hsub
    have hf_adj : ∀ a b, paley17.Adj (f a) (f b) ↔ paley17.Adj a b := fun a b ↦ by
      simp only [paley17_adj, f]
      refine and_congr ⟨fun h h0 ↦ h (by rw [h0]), fun h h0 ↦ h (hf_inj h0)⟩ ?_
      rw [show c * (a - x₀) - c * (b - x₀) = c * (a - b) by ring]
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨w * r', ?_⟩
        calc a - b = (1 * 1) * (a - b) := by ring
          _ = ((r' * r) * (r' * r)) * (a - b) := by rw [hrr']
          _ = (r' * r') * ((r * r) * (a - b)) := by ring
          _ = (r' * r') * (w * w) := by rw [← hw]
          _ = (w * r') * (w * r') := by ring
      · rintro ⟨w, hw⟩
        refine ⟨r * w, ?_⟩
        calc c * (a - b) = (r * r) * (w * w) := by rw [hw]
          _ = (r * w) * (r * w) := by ring
    let t : Finset (ZMod 17) := s.image f
    have ht_indep : paley17.IsIndepSet (t : Set (ZMod 17)) := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      rw [hf_adj]
      exact hs.isIndepSet ha' hb' (fun h ↦ hab (congrArg f h))
    have ht_card : 4 ≤ t.card := by
      rw [Finset.card_image_of_injective _ hf_inj]; exact h4
    have h0_mem : (0 : ZMod 17) ∈ t := Finset.mem_image.mpr ⟨x₀, hx₀, by simp [f]⟩
    have h3_mem : (3 : ZMod 17) ∈ t := Finset.mem_image.mpr ⟨x₁, hx₁_mem, hcz⟩
    have hrem_card : 2 ≤ ((t.erase 0).erase 3).card := by
      have h3_er : (3 : ZMod 17) ∈ t.erase 0 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
      rw [Finset.card_erase_of_mem h3_er, Finset.card_erase_of_mem h0_mem]
      omega
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < ((t.erase 0).erase 3).card)
    have hrem_er : 1 ≤ (((t.erase 0).erase 3).erase y₁).card := by
      rw [Finset.card_erase_of_mem hy₁]; omega
    obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp (by omega : 0 < (((t.erase 0).erase 3).erase y₁).card)
    have hy₂_ne : y₂ ≠ y₁ := (Finset.mem_erase.mp hy₂).1
    have hy₂_rem : y₂ ∈ (t.erase 0).erase 3 := (Finset.mem_erase.mp hy₂).2
    have hy₁3 : y₁ ≠ 3 := (Finset.mem_erase.mp hy₁).1
    have hy₁0 : y₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₁).2).1
    have hy₁t : y₁ ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₁).2).2
    have hy₂3 : y₂ ≠ 3 := (Finset.mem_erase.mp hy₂_rem).1
    have hy₂0 : y₂ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₂_rem).2).1
    have hy₂t : y₂ ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₂_rem).2).2
    have hy₁_or := paley17_avoid_zero_three y₁ hy₁0 hy₁3
      (ht_indep h0_mem hy₁t hy₁0.symm) (ht_indep h3_mem hy₁t hy₁3.symm)
    have hy₂_or := paley17_avoid_zero_three y₂ hy₂0 hy₂3
      (ht_indep h0_mem hy₂t hy₂0.symm) (ht_indep h3_mem hy₂t hy₂3.symm)
    have hna : ¬ paley17.Adj y₁ y₂ := ht_indep hy₁t hy₂t hy₂_ne.symm
    rcases paley17_triangle_six_ten_fourteen with ⟨h6_10, h6_14, h10_14⟩
    rcases hy₁_or with rfl | rfl | rfl <;> rcases hy₂_or with rfl | rfl | rfl
    · exact hy₂_ne rfl
    · exact hna h6_10
    · exact hna h6_14
    · exact hna h6_10.symm
    · exact hy₂_ne rfl
    · exact hna h10_14
    · exact hna h6_14.symm
    · exact hna h10_14.symm
    · exact hy₂_ne rfl
  · simpa [show ({0, 3, 6} : Finset (ZMod 17)).card = 3 by decide] using
      paley17_isIndepSet_zero_three_six.card_le_indepNum

/-! ### 3. Sinkovic's Theorem: `4 ≤ n_{≥ 0}(A)` for Every Weighted Adjacency Matrix -/

private lemma linearIndependent_basis_add {S : Fin 3 → ZMod 17} (hS : Function.Injective S)
    {w : ZMod 17 → ℝ} {x : ZMod 17} (hxS : ∀ i, S i ≠ x) (hwx : w x ≠ 0) :
    LinearIndependent ℝ
      (Fin.cons w (fun i : Fin 3 ↦ (fun z : ZMod 17 ↦ if z = S i then (1 : ℝ) else 0))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcx : c 0 = 0 := by
    have hx := congrFun hc x
    rw [Fin.sum_univ_succ] at hx
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hx
    have h0 : ∑ i : Fin 3, c i.succ * (if x = S i then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [(hxS i).symm]
    rw [h0, add_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_right hwx
  intro k
  refine Fin.cases hcx (fun i ↦ ?_) k
  have hSi := congrFun hc (S i)
  rw [Fin.sum_univ_succ] at hSi
  simp only [Fin.cons_zero, Fin.cons_succ, hcx, zero_smul, zero_add, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hSi
  have huniq : ∑ j : Fin 3, c j.succ * (if S i = S j then (1 : ℝ) else 0) = c i.succ := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hS.ne hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rwa [huniq] at hSi

private lemma adjugate_triple_pos {A : Matrix (ZMod 17) (ZMod 17) ℝ}
    (hA : A ∈ paley17.weightedAdjSet)
    (hle : (mem_weightedAdjSet_iff.mp hA).1.isHermitian.nonnegInertia ≤ 3)
    {S T : Fin 3 → ZMod 17} (hS_inj : Function.Injective S) (hT_inj : Function.Injective T)
    (hS_indep : ∀ i j, ¬ paley17.Adj (S i) (S j))
    (hT_indep : ∀ i j, ¬ paley17.Adj (T i) (T j))
    (hdisj : ∀ i j, S i ≠ T j)
    {x : ZMod 17} (hxS : ∀ i, S i ≠ x) (hxT : ∀ j, T j ≠ x) :
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ A (S i) (T j)
    let u : Fin 3 → ℝ := fun i ↦ A (S i) x
    let v : Fin 3 → ℝ := fun j ↦ A (T j) x
    0 < C.det * (v ⬝ᵥ (C.adjugate *ᵥ u)) := by
  intro C u v
  rcases mem_weightedAdjSet_iff.mp hA with ⟨hSymm, hdiag, hoff⟩
  have hA_symm : ∀ a b, A a b = A b a := fun a b ↦ congrFun (congrFun hSymm.eq b) a
  have hsymm_quad : ∀ p q : ZMod 17 → ℝ, p ⬝ᵥ (A *ᵥ q) = q ⬝ᵥ (A *ᵥ p) := fun p q ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hA_symm a b]; ring
  have hA_SS : ∀ i j, A (S i) (S j) = 0 := fun i j ↦ by
    by_cases hij : S i = S j
    · rw [hij]; exact hdiag (S j)
    · exact hoff (S i) (S j) hij (hS_indep i j)
  have hA_TT : ∀ i j, A (T i) (T j) = 0 := fun i j ↦ by
    by_cases hij : T i = T j
    · rw [hij]; exact hdiag (T j)
    · exact hoff (T i) (T j) hij (hT_indep i j)
  let e : ZMod 17 → (ZMod 17 → ℝ) := fun a z ↦ if z = a then 1 else 0
  have he_dot : ∀ a (q : ZMod 17 → ℝ), e a ⬝ᵥ q = q a := fun a q ↦ by
    simp [e, dotProduct]
  have hA_mulVec_e : ∀ b, A *ᵥ e b = fun z ↦ A z b := fun b ↦ by
    ext z; simp [Matrix.mulVec, dotProduct, e]
  have he_A_e : ∀ a b, e a ⬝ᵥ (A *ᵥ e b) = A a b := fun a b ↦ by
    rw [he_dot, hA_mulVec_e]
  have hC_det_ne : C.det ≠ 0 := by
    intro hdet0
    obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, w j₀ ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hw_ne (funext hnone)
    let v3 : ZMod 17 → ℝ := ∑ j : Fin 3, w j • e (T j)
    have hv3_at : v3 (T j₀) = w j₀ := by
      simp only [v3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hjj₀; simp [hT_inj.ne hjj₀.symm]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    let vecs : Fin 4 → (ZMod 17 → ℝ) := Fin.cons v3 (fun i : Fin 3 ↦ e (S i))
    have hli : LinearIndependent ℝ vecs :=
      linearIndependent_basis_add hS_inj (fun i ↦ hdisj i j₀) (hv3_at ▸ hj₀)
    let U : Submodule ℝ (ZMod 17 → ℝ) := Submodule.span ℝ (Set.range vecs)
    have hfinU : Module.finrank ℝ U = 4 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hAv3_S : ∀ i : Fin 3, e (S i) ⬝ᵥ (A *ᵥ v3) = 0 := fun i ↦ by
      simp only [v3, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, he_A_e]
      have hci := congrFun hw_ker i
      simpa [Matrix.mulVec, dotProduct, C, mul_comm] using hci
    have hv3_Av3 : v3 ⬝ᵥ (A *ᵥ v3) = 0 := by
      simp only [v3, sum_dotProduct, smul_dotProduct, Matrix.mulVec_sum, Matrix.mulVec_smul,
        dotProduct_sum, dotProduct_smul, smul_eq_mul, he_A_e, hA_TT, mul_zero,
        Finset.sum_const_zero]
    have hvecs_zero : ∀ a b : Fin 4, vecs a ⬝ᵥ (A *ᵥ vecs b) = 0 := fun a b ↦ by
      refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
      · exact hv3_Av3
      · simp only [vecs, Fin.cons_zero, Fin.cons_succ]
        rw [hsymm_quad]; exact hAv3_S j
      · simp only [vecs, Fin.cons_zero, Fin.cons_succ]
        exact hAv3_S i
      · simp only [vecs, Fin.cons_succ]; rw [he_A_e, hA_SS]
    have hU_nonneg : ∀ q ∈ U, 0 ≤ RCLike.re (star q ⬝ᵥ (A *ᵥ q)) := fun q hq ↦ by
      rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hq with ⟨c, rfl⟩
      simp only [RCLike.re_to_real, star_trivial, sum_dotProduct, smul_dotProduct,
        Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul,
        hvecs_zero, mul_zero, Finset.sum_const_zero, le_refl]
    have h4le := hSymm.isHermitian.finrank_le_nonnegInertia_of_nonneg U hU_nonneg
    omega
  let α : ℝ := C.det
  let y : Fin 3 → ℝ := -(C.adjugate *ᵥ u)
  let z : Fin 3 → ℝ := -(Cᵀ.adjugate *ᵥ v)
  have hCy : C *ᵥ y = -α • u := by
    simp only [y, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul, α]
  have hCTz : Cᵀ *ᵥ z = -α • v := by
    simp only [z, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.det_transpose, Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul, α]
  let w : ZMod 17 → ℝ :=
    α • e x + (∑ i : Fin 3, z i • e (S i)) + ∑ j : Fin 3, y j • e (T j)
  have hwx : w x = α := by
    have hS0 : (∑ i : Fin 3, z i • e (S i)) x = 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [(hxS i).symm]
    have hT0 : (∑ j : Fin 3, y j • e (T j)) x = 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [(hxT j).symm]
    simp [w, hS0, hT0, e]
  let vecs : Fin 4 → (ZMod 17 → ℝ) := Fin.cons w (fun i : Fin 3 ↦ e (S i))
  have hli : LinearIndependent ℝ vecs := linearIndependent_basis_add hS_inj hxS (hwx ▸ hC_det_ne)
  let U : Submodule ℝ (ZMod 17 → ℝ) := Submodule.span ℝ (Set.range vecs)
  have hfinU : Module.finrank ℝ U = 4 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hSw : ∀ i : Fin 3, e (S i) ⬝ᵥ (A *ᵥ w) = 0 := fun i ↦ by
    simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum, dotProduct_add,
      dotProduct_smul, dotProduct_sum, smul_eq_mul, he_A_e, hA_SS, mul_zero,
      Finset.sum_const_zero, add_zero]
    have hCyi : (C *ᵥ y) i = ∑ j : Fin 3, y j * A (S i) (T j) := by
      simp [Matrix.mulVec, dotProduct, C, mul_comm]
    rw [← hCyi, hCy]
    simp [u]
  have hTw : ∀ j : Fin 3, e (T j) ⬝ᵥ (A *ᵥ w) = 0 := fun j ↦ by
    simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum, dotProduct_add,
      dotProduct_smul, dotProduct_sum, smul_eq_mul, he_A_e, hA_TT, mul_zero,
      Finset.sum_const_zero, add_zero]
    have hCTzj : (Cᵀ *ᵥ z) j = ∑ i : Fin 3, z i * A (T j) (S i) := by
      simp [Matrix.mulVec, dotProduct, C, hA_symm, mul_comm]
    rw [← hCTzj, hCTz]
    simp [v]
  have hxAw : e x ⬝ᵥ (A *ᵥ w) = z ⬝ᵥ u + y ⬝ᵥ v := by
    simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum, dotProduct_add,
      dotProduct_smul, dotProduct_sum, smul_eq_mul, he_A_e, hdiag x, mul_zero, zero_add]
    congr 1
    · simp only [dotProduct, u]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hA_symm x (S i), mul_comm]
    · simp only [dotProduct, v]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hA_symm x (T j), mul_comm]
  have hwAw : w ⬝ᵥ (A *ᵥ w) = -2 * (α * (v ⬝ᵥ (C.adjugate *ᵥ u))) := by
    have h1 : w ⬝ᵥ (A *ᵥ w) = α * (z ⬝ᵥ u + y ⬝ᵥ v) := by
      calc w ⬝ᵥ (A *ᵥ w)
          = α * (e x ⬝ᵥ (A *ᵥ w)) + (∑ i : Fin 3, z i * (e (S i) ⬝ᵥ (A *ᵥ w))) +
              ∑ j : Fin 3, y j * (e (T j) ⬝ᵥ (A *ᵥ w)) := by
            simp only [w, add_dotProduct, smul_dotProduct, sum_dotProduct, smul_eq_mul]
        _ = α * (z ⬝ᵥ u + y ⬝ᵥ v) := by simp [hxAw, hSw, hTw]
    have hy : y ⬝ᵥ v = -(v ⬝ᵥ (C.adjugate *ᵥ u)) := by
      simp only [y, neg_dotProduct]; rw [dotProduct_comm]
    have hz : z ⬝ᵥ u = -(v ⬝ᵥ (C.adjugate *ᵥ u)) := by
      simp only [z, neg_dotProduct]
      rw [← Matrix.adjugate_transpose]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, hy, hz]; ring
  by_contra! hle0
  have hw_nonneg : 0 ≤ w ⬝ᵥ (A *ᵥ w) := by rw [hwAw]; linarith
  have hU_nonneg : ∀ q ∈ U, 0 ≤ RCLike.re (star q ⬝ᵥ (A *ᵥ q)) := fun q hq ↦ by
    rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hq with ⟨c, rfl⟩
    have hexp : ∑ a : Fin 4, c a • vecs a = c 0 • w + ∑ i : Fin 3, c i.succ • e (S i) := by
      rw [Fin.sum_univ_succ]; rfl
    rw [hexp]
    have hS_orth : ∀ i : Fin 3, w ⬝ᵥ (A *ᵥ e (S i)) = 0 := fun i ↦ by
      rw [hsymm_quad]; exact hSw i
    have hquad : (c 0 • w + ∑ i : Fin 3, c i.succ • e (S i)) ⬝ᵥ
        (A *ᵥ (c 0 • w + ∑ i : Fin 3, c i.succ • e (S i))) = c 0 ^ 2 * (w ⬝ᵥ (A *ᵥ w)) := by
      simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_sum, dotProduct_add, dotProduct_smul, dotProduct_sum,
        smul_eq_mul, hSw, hS_orth, he_A_e, hA_SS, mul_zero, Finset.sum_const_zero, add_zero]
      ring
    simpa [RCLike.re_to_real, star_trivial, hquad] using mul_nonneg (sq_nonneg (c 0)) hw_nonneg
  have h4le := hSymm.isHermitian.finrank_le_nonnegInertia_of_nonneg U hU_nonneg
  omega

private lemma det_mul_adjugate_fin_three (C : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    C.det * (v ⬝ᵥ (C.adjugate *ᵥ u)) =
      (C 0 0 * (C 1 1 * C 2 2 - C 1 2 * C 2 1) -
        C 0 1 * (C 1 0 * C 2 2 - C 1 2 * C 2 0) +
        C 0 2 * (C 1 0 * C 2 1 - C 1 1 * C 2 0)) *
      (v 0 * ((C 1 1 * C 2 2 - C 1 2 * C 2 1) * u 0 +
          (-(C 0 1 * C 2 2 - C 0 2 * C 2 1)) * u 1 +
          (C 0 1 * C 1 2 - C 0 2 * C 1 1) * u 2) +
        v 1 * ((-(C 1 0 * C 2 2 - C 1 2 * C 2 0)) * u 0 +
          (C 0 0 * C 2 2 - C 0 2 * C 2 0) * u 1 +
          (-(C 0 0 * C 1 2 - C 0 2 * C 1 0)) * u 2) +
        v 2 * ((C 1 0 * C 2 1 - C 1 1 * C 2 0) * u 0 +
          (-(C 0 0 * C 2 1 - C 0 1 * C 2 0)) * u 1 +
          (C 0 0 * C 1 1 - C 0 1 * C 1 0) * u 2)) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.adjugate_fin_three,
    Matrix.det_fin_three]
  ring

/-- **Sinkovic's theorem (`thm:sinkovic`)**: every real symmetric weighted adjacency matrix `A`
of the 17-vertex Paley graph has at least `4` non-negative eigenvalues (`4 ≤ nonnegInertia`). -/
theorem four_le_nonnegInertia_paley17 {A : Matrix (ZMod 17) (ZMod 17) ℝ}
    (hA : A ∈ paley17.weightedAdjSet) :
    4 ≤ (mem_weightedAdjSet_iff.mp hA).1.isHermitian.nonnegInertia := by
  by_contra! hlt
  have hle : (mem_weightedAdjSet_iff.mp hA).1.isHermitian.nonnegInertia ≤ 3 := by omega
  rcases mem_weightedAdjSet_iff.mp hA with ⟨-, -, hoff⟩
  let S : Fin 3 → ZMod 17 := ![0, 3, 6]
  have hS_inj : Function.Injective S := by decide
  have hS_indep : ∀ i j, ¬ paley17.Adj (S i) (S j) := by decide
  have hpos_of : ∀ (T : Fin 3 → ZMod 17) (x : ZMod 17),
      Function.Injective T → (∀ i j, ¬ paley17.Adj (T i) (T j)) → (∀ i j, S i ≠ T j) →
      (∀ i, S i ≠ x) → (∀ j, T j ≠ x) →
      0 < (Matrix.of fun i j ↦ A (S i) (T j)).det *
        ((fun j ↦ A (T j) x) ⬝ᵥ ((Matrix.of fun i j ↦ A (S i) (T j)).adjugate *ᵥ
          (fun i ↦ A (S i) x))) :=
    fun T x hTi hTind hdisj hxS hxT ↦
      adjugate_triple_pos hA hle hS_inj hTi hS_indep hTind hdisj hxS hxT
  -- Triple 1: T = ![1, 8, 11], x = 4
  have h1 := hpos_of ![1, 8, 11] 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [det_mul_adjugate_fin_three] at h1
  simp only [S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd, Function.comp_apply,
    Fin.succ_zero_eq_one] at h1
  rw [hoff 0 11 (by decide) (by decide), hoff 3 8 (by decide) (by decide),
    hoff 6 1 (by decide) (by decide), hoff 6 11 (by decide) (by decide),
    hoff 1 4 (by decide) (by decide), hoff 11 4 (by decide) (by decide)] at h1
  have h1' : 0 < A 0 1 * A 0 1 * A 3 11 * A 3 11 * A 6 4 * A 8 4 * A 6 8 := by linarith
  -- Triple 2: T = ![2, 13, 16], x = 8
  have h2 := hpos_of ![2, 13, 16] 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [det_mul_adjugate_fin_three] at h2
  simp only [S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd, Function.comp_apply,
    Fin.succ_zero_eq_one] at h2
  rw [hoff 3 13 (by decide) (by decide), hoff 6 13 (by decide) (by decide),
    hoff 6 16 (by decide) (by decide), hoff 3 8 (by decide) (by decide),
    hoff 2 8 (by decide) (by decide), hoff 13 8 (by decide) (by decide)] at h2
  have h2' : 0 < -(A 0 13 * A 0 13 * A 3 2 * A 6 2 * A 3 16 * A 6 8 * A 16 8) := by linarith
  -- Triple 3: T = ![2, 9, 16], x = 14
  have h3 := hpos_of ![2, 9, 16] 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [det_mul_adjugate_fin_three] at h3
  simp only [S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd, Function.comp_apply,
    Fin.succ_zero_eq_one] at h3
  rw [hoff 3 9 (by decide) (by decide), hoff 6 9 (by decide) (by decide),
    hoff 6 16 (by decide) (by decide), hoff 0 14 (by decide) (by decide),
    hoff 3 14 (by decide) (by decide), hoff 2 14 (by decide) (by decide),
    hoff 9 14 (by decide) (by decide)] at h3
  have h3' : 0 < -(A 0 9 * A 0 9 * A 16 14 * A 3 2 * A 6 2 * A 3 16 * A 6 14) := by linarith
  -- Triple 4: T = ![8, 11, 14], x = 4
  have h4 := hpos_of ![8, 11, 14] 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [det_mul_adjugate_fin_three] at h4
  simp only [S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd, Function.comp_apply,
    Fin.succ_zero_eq_one] at h4
  rw [hoff 0 11 (by decide) (by decide), hoff 0 14 (by decide) (by decide),
    hoff 3 8 (by decide) (by decide), hoff 3 14 (by decide) (by decide),
    hoff 6 11 (by decide) (by decide), hoff 11 4 (by decide) (by decide),
    hoff 14 4 (by decide) (by decide)] at h4
  have h4' : 0 < A 0 4 * A 0 8 * A 3 11 * A 3 11 * A 8 4 * A 6 14 * A 6 14 := by linarith
  -- Triple 5: T = ![4, 11, 16], x = 14
  have h5 := hpos_of ![4, 11, 16] 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [det_mul_adjugate_fin_three] at h5
  simp only [S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd, Function.comp_apply,
    Fin.succ_zero_eq_one] at h5
  rw [hoff 0 11 (by decide) (by decide), hoff 6 11 (by decide) (by decide),
    hoff 6 16 (by decide) (by decide), hoff 0 14 (by decide) (by decide),
    hoff 3 14 (by decide) (by decide), hoff 4 14 (by decide) (by decide),
    hoff 11 14 (by decide) (by decide)] at h5
  have h5' : 0 < -(A 0 16 * A 0 4 * A 16 14 * A 3 11 * A 3 11 * A 6 4 * A 6 14) := by linarith
  -- Triple 6: T = ![5, 11, 16], x = 8
  have h6 := hpos_of ![5, 11, 16] 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [det_mul_adjugate_fin_three] at h6
  simp only [S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd, Function.comp_apply,
    Fin.succ_zero_eq_one] at h6
  rw [hoff 0 5 (by decide) (by decide), hoff 0 11 (by decide) (by decide),
    hoff 6 11 (by decide) (by decide), hoff 6 16 (by decide) (by decide),
    hoff 3 8 (by decide) (by decide), hoff 5 8 (by decide) (by decide),
    hoff 11 8 (by decide) (by decide)] at h6
  have h6' : 0 < A 0 16 * A 0 8 * A 3 11 * A 3 11 * A 6 5 * A 6 5 * A 16 8 := by linarith
  have hprod_pos :
      0 < (A 0 1 * A 0 1 * A 3 11 * A 3 11 * A 6 4 * A 8 4 * A 6 8) *
        (-(A 0 13 * A 0 13 * A 3 2 * A 6 2 * A 3 16 * A 6 8 * A 16 8)) *
        (-(A 0 9 * A 0 9 * A 16 14 * A 3 2 * A 6 2 * A 3 16 * A 6 14)) *
        (A 0 4 * A 0 8 * A 3 11 * A 3 11 * A 8 4 * A 6 14 * A 6 14) *
        (-(A 0 16 * A 0 4 * A 16 14 * A 3 11 * A 3 11 * A 6 4 * A 6 14)) *
        (A 0 16 * A 0 8 * A 3 11 * A 3 11 * A 6 5 * A 6 5 * A 16 8) :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h1' h2') h3') h4') h5') h6'
  have hprod_neg :
      (A 0 1 * A 0 1 * A 3 11 * A 3 11 * A 6 4 * A 8 4 * A 6 8) *
        (-(A 0 13 * A 0 13 * A 3 2 * A 6 2 * A 3 16 * A 6 8 * A 16 8)) *
        (-(A 0 9 * A 0 9 * A 16 14 * A 3 2 * A 6 2 * A 3 16 * A 6 14)) *
        (A 0 4 * A 0 8 * A 3 11 * A 3 11 * A 8 4 * A 6 14 * A 6 14) *
        (-(A 0 16 * A 0 4 * A 16 14 * A 3 11 * A 3 11 * A 6 4 * A 6 14)) *
        (A 0 16 * A 0 8 * A 3 11 * A 3 11 * A 6 5 * A 6 5 * A 16 8) =
      -(A 0 1 * A 0 13 * A 0 16 * A 0 4 * A 0 8 * A 0 9 * A 16 14 * A 3 2 * A 6 2 *
          A 3 11 ^ 4 * A 3 16 * A 6 4 * A 8 4 * A 6 5 * A 6 14 ^ 2 * A 6 8 * A 16 8) ^ 2 := by
    ring
  rw [hprod_neg] at hprod_pos
  linarith [sq_nonneg (A 0 1 * A 0 13 * A 0 16 * A 0 4 * A 0 8 * A 0 9 * A 16 14 * A 3 2 *
    A 6 2 * A 3 11 ^ 4 * A 3 16 * A 6 4 * A 8 4 * A 6 5 * A 6 14 ^ 2 * A 6 8 * A 16 8)]

end SimpleGraph

end Papers.arxiv_2312_04925
