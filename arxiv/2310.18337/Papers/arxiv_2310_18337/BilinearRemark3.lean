module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krassimira Vlachkova, "Testing tensor
   product B\'{e}zier surfaces for coincidence: A comprehensive solution", arXiv:2310.18337
   (v1), https://arxiv.org/abs/2310.18337. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18337.BilinearAlg

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Remark 3: Non-Uniqueness of Bilinear Coincidence Decompositions

Formalizes Remark 3 (`rmk3_nonunique_bilinear_decomp`) from Section 2.2 of Krassimira Vlachkova,
*Testing tensor product Bézier surfaces for coincidence: A comprehensive solution*
(`arXiv:2310.18337v1`), showing that when the shared parameter domain `G` is a non-rectangular
hexagon, `S₁ ∩ S₂` admits multiple distinct tensor product Bézier decompositions, under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2310_18337

open Finset

section Remark3NonUniqueness

private def rmk3P1 : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | ⟨0, _⟩, ⟨0, _⟩ => pt3 0 0 0
  | ⟨1, _⟩, ⟨0, _⟩ => pt3 1 0 0
  | ⟨0, _⟩, ⟨1, _⟩ => pt3 0 1 0
  | ⟨1, _⟩, ⟨1, _⟩ => pt3 1 1 1

private lemma evalTPB_rmk3P1 (u v : ℝ) : evalTPB rmk3P1 u v = pt3 u v (u * v) := by
  ext k; fin_cases k <;>
    simp [evalTPB_apply, Fin.sum_univ_two, Bezier.bernsteinEval_def, rmk3P1] <;> ring

private def coordProjAlg (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ where
  toFun v := v k; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma coordProjAlg_apply (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    coordProjAlg k v = v k := rfl

private lemma curve1_irred_pt3 (c : Fin 2 → EuclideanSpace ℝ (Fin 3)) (h : c 1 ≠ c 0) :
    IsIrreducibleCurve c := by
  have hne : curveDelta c ≠ 0 :=
    (by rw [curveDelta_def, Fin.sum_univ_two]; norm_num; module : curveDelta c = c 1 - c 0) ▸
      sub_ne_zero.mpr h
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, curveDelta c k ≠ 0 := by
    by_contra h0; push Not at h0; exact hne (by ext i; exact h0 i)
  exact isIrreducibleCurve_of_coord_deg_one le_rfl c hne ⟨coordProjAlg k, by
    rw [coordProjAlg_apply, curveMonomialCoeff_last]; exact hk, fun i hi ↦ by
      have := i.isLt; omega⟩

private lemma isIrreducibleCurve_deg2_pt3 {c : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (x₀ x₁ y₀ y₁ z₀ z₁ z₂ : ℝ)
    (hc : ∀ t : ℝ, Bezier.evalCurve 2 c t =
      pt3 (x₀ + x₁ * t) (y₀ + y₁ * t) (z₀ + z₁ * t + z₂ * t ^ 2))
    (hz₂ : z₂ ≠ 0 := by norm_num) (hx₁ : x₁ ≠ 0 := by norm_num) : IsIrreducibleCurve c := by
  let coeff : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![pt3 x₀ y₀ z₀, pt3 x₁ y₁ z₁, pt3 0 0 z₂]
  have hm (i : Fin 3) : curveMonomialCoeff c i = coeff i := sub_eq_zero.mp <|
    eq_zero_of_sum_pow_eq_zero_forall (fun j ↦ curveMonomialCoeff c j - coeff j) (fun t ↦ by
      simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, ← evalCurve_eq_sum_monomial]
      rw [hc t, Fin.sum_univ_three]; ext m; fin_cases m <;> simp [coeff] <;> ring) i
  exact isIrreducibleCurve_of_coord_deg_one (by decide) c
    (fun h ↦ hz₂ (by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
      rw [← curveMonomialCoeff_last, hm] at h2; simpa [coeff] using h2))
    ⟨coordProjAlg 0, by rw [coordProjAlg_apply, hm]; simpa [coeff] using hx₁, fun i hi ↦ by
      have hi2 : i = 2 := Fin.ext (by have := i.isLt; change i.1 = 2; omega)
      subst hi2; rw [coordProjAlg_apply, hm]; simp [coeff]⟩

private lemma isIrreducibleTPB_rmk3P1 : IsIrreducibleTPB rmk3P1 := by
  rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ curve1_irred_pt3 _ ?_, fun i ↦ curve1_irred_pt3 _ ?_⟩
  · fin_cases j <;> intro h <;> simp [rmk3P1, pt3_eq_iff] at h
  · fin_cases i <;> intro h <;> simp [rmk3P1, pt3_eq_iff] at h

private lemma curve2_mid_pt {E : Type*} [AddCommGroup E] [Module ℝ E] (c : Fin 3 → E) :
    c 1 = (2 : ℝ) • Bezier.evalCurve 2 c (1 / 2) - (1 / 2 : ℝ) • (c 0 + c 2) := by
  rw [Bezier.evalCurve_def, Fin.sum_univ_three]; simp only [Bezier.bernsteinEval_def]; norm_num
  module

private lemma isIrreducibleTPB_rmk3P2 :
    IsIrreducibleTPB (reparamTPBBilinear rmk3P1
      (3 / 4) (-1 / 4) (5 / 4) (1 / 4) (1 / 4) (5 / 4) (-1 / 4) (3 / 4)) := by
  let p₂ := reparamTPBBilinear rmk3P1
    (3 / 4) (-1 / 4) (5 / 4) (1 / 4) (1 / 4) (5 / 4) (-1 / 4) (3 / 4)
  have hev (s t : ℝ) : evalTPB p₂ s t = pt3 (3 / 4 + s / 2 - t) (-1 / 4 + s / 2 + t)
      ((3 / 4 + s / 2 - t) * (-1 / 4 + s / 2 + t)) := by
    dsimp only [p₂]; rw [evalTPB_reparamTPBBilinear, bilinearReparam_apply, evalTPB_rmk3P1,
      pt3_eq_iff]; exact ⟨by ring, by ring, by ring⟩
  have he2 : (2 : Fin 3) = Fin.last 2 := rfl
  change IsIrreducibleTPB p₂; rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact isIrreducibleCurve_deg2_pt3 (3 / 4) (1 / 2) (-1 / 4) (1 / 2) (-3 / 16) (1 / 4) (1 / 4)
        fun s ↦ by rw [← evalTPB_zero_right, hev, pt3_eq_iff]; exact ⟨by ring, by ring, by ring⟩
    · refine isIrreducibleCurve_deg2_pt3 (1 / 4) (1 / 2) (1 / 4) (1 / 2) (5 / 16) (1 / 4) (1 / 4)
        fun s ↦ ?_
      have hm := curve2_mid_pt (fun j' : Fin 3 ↦ Bezier.evalCurve 2 (fun i' ↦ p₂ i' j') s)
      rw [← evalTPB_eq_evalCurve_swap, ← evalTPB_zero_right, he2, ← evalTPB_one_right,
        hev, hev, hev] at hm; rw [hm]; ext m; fin_cases m <;> simp <;> ring
    · exact isIrreducibleCurve_deg2_pt3 (-1 / 4) (1 / 2) (3 / 4) (1 / 2) (-3 / 16) (1 / 4)
        (1 / 4) fun s ↦ by
          rw [he2, ← evalTPB_one_right, hev, pt3_eq_iff]; exact ⟨by ring, by ring, by ring⟩
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact isIrreducibleCurve_deg2_pt3 (3 / 4) (-1) (-1 / 4) 1 (-3 / 16) 1 (-1)
        fun t ↦ by rw [← evalTPB_zero_left, hev, pt3_eq_iff]; exact ⟨by ring, by ring, by ring⟩
    · refine isIrreducibleCurve_deg2_pt3 1 (-1) 0 1 (-1 / 16) 1 (-1) fun t ↦ ?_
      have hm := curve2_mid_pt (fun i' : Fin 3 ↦ Bezier.evalCurve 2 (p₂ i') t)
      rw [← evalTPB_eq_evalCurve, ← evalTPB_zero_left, he2, ← evalTPB_one_left,
        hev, hev, hev] at hm; rw [hm]; ext m; fin_cases m <;> simp <;> ring
    · exact isIrreducibleCurve_deg2_pt3 (5 / 4) (-1) (1 / 4) 1 (5 / 16) 1 (-1)
        fun t ↦ by
          rw [he2, ← evalTPB_one_left, hev, pt3_eq_iff]; exact ⟨by ring, by ring, by ring⟩

private lemma comb4_mem_Icc (lo hi α β γ δ s t : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hb : (lo ≤ α ∧ α ≤ hi) ∧ (lo ≤ β ∧ β ≤ hi) ∧ (lo ≤ γ ∧ γ ≤ hi) ∧ (lo ≤ δ ∧ δ ≤ hi)) :
    (1 - s) * (1 - t) * α + (1 - s) * t * δ + s * t * γ + s * (1 - t) * β ∈ Set.Icc lo hi := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  constructor <;> nlinarith [mul_nonneg h1s h1t, mul_nonneg h1s ht.1, mul_nonneg hs.1 ht.1,
    mul_nonneg hs.1 h1t, hb.1.1, hb.1.2, hb.2.1.1, hb.2.1.2, hb.2.2.1.1, hb.2.2.1.2,
    hb.2.2.2.1, hb.2.2.2.2]

private lemma comb4_sum_mem (lo hi a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hb : (lo ≤ a₁ + a₂ ∧ a₁ + a₂ ≤ hi) ∧ (lo ≤ b₁ + b₂ ∧ b₁ + b₂ ≤ hi) ∧
      (lo ≤ c₁ + c₂ ∧ c₁ + c₂ ≤ hi) ∧ (lo ≤ d₁ + d₂ ∧ d₁ + d₂ ≤ hi)) :
    let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t
    lo ≤ uv.1 + uv.2 ∧ uv.1 + uv.2 ≤ hi := by
  have hm := comb4_mem_Icc lo hi (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) s t hs ht hb
  rwa [show (1 - s) * (1 - t) * (a₁ + a₂) + (1 - s) * t * (d₁ + d₂) + s * t * (c₁ + c₂) +
    s * (1 - t) * (b₁ + b₂) = (bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t).1 +
      (bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t).2 by rw [bilinearReparam_apply]; ring] at hm

private lemma div_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    a / b ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ha hb.le, div_le_one_of_le₀ hab hb.le⟩

private def rmk3Patch (P : ℝ → ℝ → Prop) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { x | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1, P u v ∧ pt3 u v (u * v) = x }

private lemma rmk3_locus_eq (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) (P : ℝ → ℝ → Prop)
    (hb : ((0 ≤ a₁ ∧ a₁ ≤ 1) ∧ (0 ≤ b₁ ∧ b₁ ≤ 1) ∧ (0 ≤ c₁ ∧ c₁ ≤ 1) ∧ (0 ≤ d₁ ∧ d₁ ≤ 1)) ∧
      ((0 ≤ a₂ ∧ a₂ ≤ 1) ∧ (0 ≤ b₂ ∧ b₂ ≤ 1) ∧ (0 ≤ c₂ ∧ c₂ ≤ 1) ∧ (0 ≤ d₂ ∧ d₂ ≤ 1)))
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t; P uv.1 uv.2)
    (hinv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, P u v →
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t = (u, v)) :
    tpbLocus (reparamTPBBilinear rmk3P1 a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) = rmk3Patch P := by
  ext x; simp only [tpbLocus_reparamTPBBilinear, evalTPB_rmk3P1, rmk3Patch, Set.mem_ofPred_eq]
  refine ⟨fun ⟨s, hs, t, ht, h⟩ ↦ ?_, fun ⟨u, hu, v, hv, hP, h⟩ ↦
    let ⟨s, hs, t, ht, huv⟩ := hinv u hu v hv hP; ⟨s, hs, t, ht, by rw [huv, h]⟩⟩
  refine ⟨_, ?_, _, ?_, hf s hs t ht, h⟩ <;> rw [bilinearReparam_apply] <;>
    [exact comb4_mem_Icc 0 1 a₁ b₁ c₁ d₁ s t hs ht hb.1;
     exact comb4_mem_Icc 0 1 a₂ b₂ c₂ d₂ s t hs ht hb.2]

private lemma rmk3_locus_ne (u₀ v₀ : ℝ) {P₁ P₂ : ℝ → ℝ → Prop}
    (h : u₀ ∈ Set.Icc (0 : ℝ) 1 ∧ v₀ ∈ Set.Icc (0 : ℝ) 1 ∧ P₁ u₀ v₀ ∧ ¬ P₂ u₀ v₀) :
    rmk3Patch P₁ ≠ rmk3Patch P₂ := fun heq ↦ by
  have hm : pt3 u₀ v₀ (u₀ * v₀) ∈ rmk3Patch P₁ := ⟨u₀, h.1, v₀, h.2.1, h.2.2.1, rfl⟩
  rw [heq] at hm; rcases hm with ⟨u, _, v, _, hP₂, hpt⟩
  rw [pt3_eq_iff] at hpt; exact h.2.2.2 (hpt.1 ▸ hpt.2.1 ▸ hP₂)

private lemma rmk3_sharedDomain_eq :
    bilinearSharedDomain (3 / 4) (-1 / 4) (5 / 4) (1 / 4) (1 / 4) (5 / 4) (-1 / 4) (3 / 4) =
      { uv : ℝ × ℝ | uv.1 ∈ Set.Icc (0 : ℝ) 1 ∧ uv.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        1 / 2 ≤ uv.1 + uv.2 ∧ uv.1 + uv.2 ≤ 3 / 2 } := by
  ext ⟨u, v⟩; rw [mem_bilinearSharedDomain_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hu, hv, s, hs, t, _, heq⟩; simp only [bilinearReparam_apply] at heq
    have := congrArg Prod.fst heq; have := congrArg Prod.snd heq
    exact ⟨hu, hv, by linarith [hs.1], by linarith [hs.2]⟩
  · rintro ⟨hu, hv, _, _⟩
    refine ⟨hu, hv, u + v - 1 / 2, ⟨by linarith, by linarith⟩, (v - u + 1) / 2,
      ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩,
      by rw [bilinearReparam_apply, Prod.ext_iff]; exact ⟨by ring, by ring⟩⟩

private lemma rmk3_inter_eq :
    tpbLocus rmk3P1 ∩ tpbLocus (reparamTPBBilinear rmk3P1
        (3 / 4) (-1 / 4) (5 / 4) (1 / 4) (1 / 4) (5 / 4) (-1 / 4) (3 / 4)) =
      rmk3Patch fun u v ↦ 1 / 2 ≤ u + v ∧ u + v ≤ 3 / 2 := by
  ext x; simp only [Set.mem_inter_iff, mem_tpbLocus_iff, evalTPB_reparamTPBBilinear,
    evalTPB_rmk3P1, rmk3Patch, Set.mem_ofPred_eq]; constructor
  · rintro ⟨⟨u, hu, v, hv, rfl⟩, ⟨s, hs, t, _ht, heq⟩⟩
    rw [bilinearReparam_apply, pt3_eq_iff] at heq
    exact ⟨u, hu, v, hv, ⟨by linarith [hs.1, heq.1, heq.2.1],
      by linarith [hs.2, heq.1, heq.2.1]⟩, rfl⟩
  · rintro ⟨u, hu, v, hv, _, _, rfl⟩
    refine ⟨⟨u, hu, v, hv, rfl⟩, ⟨u + v - 1 / 2, ⟨by linarith, by linarith⟩,
      (v - u + 1) / 2, ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩,
      by rw [bilinearReparam_apply, pt3_eq_iff]; exact ⟨by ring, by ring, by ring⟩⟩⟩

private lemma rmk3_q1_locus :
    tpbLocus (reparamTPBBilinear rmk3P1 (1 / 2) 0 1 0 0 1 0 (1 / 2)) =
      rmk3Patch fun u v ↦ 1 / 2 ≤ u + v ∧ u + v ≤ 1 :=
  rmk3_locus_eq (1 / 2) 0 1 0 0 1 0 (1 / 2) _ (by norm_num)
    (fun s hs t ht ↦ comb4_sum_mem (1 / 2) 1 _ _ _ _ _ _ _ _ s t hs ht (by norm_num))
    fun u hu v hv ⟨_, _⟩ ↦ ⟨2 * (u + v) - 1, ⟨by linarith, by linarith⟩, v / (u + v),
      div_mem_Icc hv.1 (by linarith [hu.1]) (by linarith), by
        rw [bilinearReparam_apply]; ext <;> dsimp <;>
          field_simp [show u + v ≠ 0 by linarith] <;> ring⟩

private lemma rmk3_q2_locus :
    tpbLocus (reparamTPBBilinear rmk3P1 (1 / 2) 1 0 1 1 0 1 (1 / 2)) =
      rmk3Patch fun u v ↦ 1 ≤ u + v ∧ u + v ≤ 3 / 2 :=
  rmk3_locus_eq (1 / 2) 1 0 1 1 0 1 (1 / 2) _ (by norm_num)
    (fun s hs t ht ↦ comb4_sum_mem 1 (3 / 2) _ _ _ _ _ _ _ _ s t hs ht (by norm_num))
    fun u hu v hv ⟨_, _⟩ ↦ ⟨3 - 2 * (u + v), ⟨by linarith, by linarith⟩, (1 - v) / (2 - u - v),
      div_mem_Icc (by linarith [hv.2]) (by linarith [hu.2]) (by linarith), by
        rw [bilinearReparam_apply]; ext <;> dsimp <;>
          field_simp [show 2 - u - v ≠ 0 by linarith] <;> ring⟩

private lemma rmk3_q3_locus :
    tpbLocus (reparamTPBBilinear rmk3P1 0 (1 / 2) (1 / 2) 0 (1 / 2) 1 0 1) =
      rmk3Patch fun u v ↦ (1 / 2 ≤ u + v ∧ u + v ≤ 3 / 2) ∧ u ≤ 1 / 2 :=
  rmk3_locus_eq 0 (1 / 2) (1 / 2) 0 (1 / 2) 1 0 1 _ (by norm_num)
    (fun s hs t ht ↦ ⟨comb4_sum_mem (1 / 2) (3 / 2) _ _ _ _ _ _ _ _ s t hs ht (by norm_num),
      by rw [bilinearReparam_apply]; exact
        (comb4_mem_Icc 0 (1 / 2) 0 (1 / 2) (1 / 2) 0 s t hs ht (by norm_num)).2⟩)
    fun u hu v hv ⟨_, _⟩ ↦ ⟨2 * u, ⟨by linarith [hu.1], by linarith⟩,
      (2 * u + 2 * v - 1) / (2 * u + 1),
      div_mem_Icc (by linarith) (by linarith [hv.2]) (by linarith [hu.1]), by
        rw [bilinearReparam_apply]; ext <;> dsimp <;>
          field_simp [show 2 * u + 1 ≠ 0 by linarith [hu.1]] <;> ring⟩

private lemma rmk3_q4_locus :
    tpbLocus (reparamTPBBilinear rmk3P1 (1 / 2) 0 1 0 1 (1 / 2) (1 / 2) 1) =
      rmk3Patch fun u v ↦ (1 / 2 ≤ u + v ∧ u + v ≤ 3 / 2) ∧ 1 / 2 ≤ u :=
  rmk3_locus_eq (1 / 2) 0 1 0 1 (1 / 2) (1 / 2) 1 _ (by norm_num)
    (fun s hs t ht ↦ ⟨comb4_sum_mem (1 / 2) (3 / 2) _ _ _ _ _ _ _ _ s t hs ht (by norm_num),
      by rw [bilinearReparam_apply]; exact
        (comb4_mem_Icc (1 / 2) 1 (1 / 2) 1 1 (1 / 2) s t hs ht (by norm_num)).1⟩)
    fun u hu v hv ⟨_, _⟩ ↦ ⟨2 * u - 1, ⟨by linarith, by linarith [hu.2]⟩,
      (2 * v) / (3 - 2 * u), div_mem_Icc (by linarith [hv.1]) (by linarith) (by linarith [hu.2]),
      by rw [bilinearReparam_apply]; ext <;> dsimp <;>
        field_simp [show 3 - 2 * u ≠ 0 by linarith [hu.2]] <;> ring⟩

/-- Remark 3 (`rmk3`): non-rectangular `G` admits multiple TPB decompositions of `S₁ ∩ S₂`. -/
theorem rmk3_nonunique_bilinear_decomp :
    ∃ (p₁ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3))
      (p₂ q₁ q₂ q₃ q₄ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)),
      IsIrreducibleTPB p₁ ∧ IsIrreducibleTPB p₂ ∧ HaveCoincidence p₁ p₂ ∧
      bilinearSharedDomain (3 / 4) (-1 / 4) (5 / 4) (1 / 4) (1 / 4) (5 / 4) (-1 / 4) (3 / 4) =
        { uv : ℝ × ℝ | uv.1 ∈ Set.Icc (0 : ℝ) 1 ∧ uv.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          1 / 2 ≤ uv.1 + uv.2 ∧ uv.1 + uv.2 ≤ 3 / 2 } ∧
      tpbLocus p₁ ∩ tpbLocus p₂ = tpbLocus q₁ ∪ tpbLocus q₂ ∧
      tpbLocus p₁ ∩ tpbLocus p₂ = tpbLocus q₃ ∪ tpbLocus q₄ ∧
      tpbLocus q₁ ≠ tpbLocus q₂ ∧ tpbLocus q₁ ≠ tpbLocus q₃ ∧ tpbLocus q₁ ≠ tpbLocus q₄ ∧
      tpbLocus q₂ ≠ tpbLocus q₃ ∧ tpbLocus q₂ ≠ tpbLocus q₄ ∧ tpbLocus q₃ ≠ tpbLocus q₄ := by
  let p₁ := rmk3P1
  let p₂ := reparamTPBBilinear p₁ (3 / 4) (-1 / 4) (5 / 4) (1 / 4) (1 / 4) (5 / 4) (-1 / 4) (3 / 4)
  let q₁ := reparamTPBBilinear p₁ (1 / 2) 0 1 0 0 1 0 (1 / 2)
  let q₂ := reparamTPBBilinear p₁ (1 / 2) 1 0 1 1 0 1 (1 / 2)
  let q₃ := reparamTPBBilinear p₁ 0 (1 / 2) (1 / 2) 0 (1 / 2) 1 0 1
  let q₄ := reparamTPBBilinear p₁ (1 / 2) 0 1 0 1 (1 / 2) (1 / 2) 1
  have hinter : tpbLocus p₁ ∩ tpbLocus p₂ =
      rmk3Patch fun u v ↦ 1 / 2 ≤ u + v ∧ u + v ≤ 3 / 2 := rmk3_inter_eq
  have hq₁ : tpbLocus q₁ = rmk3Patch fun u v ↦ 1 / 2 ≤ u + v ∧ u + v ≤ 1 := rmk3_q1_locus
  have hq₂ : tpbLocus q₂ = rmk3Patch fun u v ↦ 1 ≤ u + v ∧ u + v ≤ 3 / 2 := rmk3_q2_locus
  have hq₃ : tpbLocus q₃ = rmk3Patch fun u v ↦ (1 / 2 ≤ u + v ∧ u + v ≤ 3 / 2) ∧ u ≤ 1 / 2 :=
    rmk3_q3_locus
  have hq₄ : tpbLocus q₄ = rmk3Patch fun u v ↦ (1 / 2 ≤ u + v ∧ u + v ≤ 3 / 2) ∧ 1 / 2 ≤ u :=
    rmk3_q4_locus
  have hu12 : tpbLocus p₁ ∩ tpbLocus p₂ = tpbLocus q₁ ∪ tpbLocus q₂ := by
    rw [hinter, hq₁, hq₂]; ext x; constructor
    · rintro ⟨u, hu, v, hv, ⟨hlo, hhi⟩, rfl⟩
      exact (le_total (u + v) 1).elim (fun h ↦ Or.inl ⟨u, hu, v, hv, ⟨hlo, h⟩, rfl⟩)
        (fun h ↦ Or.inr ⟨u, hu, v, hv, ⟨h, hhi⟩, rfl⟩)
    · rintro (⟨u, hu, v, hv, _, rfl⟩ | ⟨u, hu, v, hv, _, rfl⟩) <;>
        exact ⟨u, hu, v, hv, ⟨by linarith, by linarith⟩, rfl⟩
  have hu34 : tpbLocus p₁ ∩ tpbLocus p₂ = tpbLocus q₃ ∪ tpbLocus q₄ := by
    rw [hinter, hq₃, hq₄]; ext x; constructor
    · rintro ⟨u, hu, v, hv, h, rfl⟩
      exact (le_total u (1 / 2)).elim (fun hle ↦ Or.inl ⟨u, hu, v, hv, ⟨h, hle⟩, rfl⟩)
        (fun hge ↦ Or.inr ⟨u, hu, v, hv, ⟨h, hge⟩, rfl⟩)
    · rintro (⟨u, hu, v, hv, h, rfl⟩ | ⟨u, hu, v, hv, h, rfl⟩) <;>
        exact ⟨u, hu, v, hv, h.1, rfl⟩
  refine ⟨p₁, p₂, q₁, q₂, q₃, q₄, isIrreducibleTPB_rmk3P1, isIrreducibleTPB_rmk3P2,
    haveCoincidence_of_gridEq_reparamTPBBilinear (gridEqUpToSymm_refl p₂),
    rmk3_sharedDomain_eq, hu12, hu34,
    hq₁ ▸ hq₂ ▸ rmk3_locus_ne 0 (1 / 2) (by norm_num),
    hq₁ ▸ hq₃ ▸ rmk3_locus_ne 1 0 (by norm_num),
    hq₁ ▸ hq₄ ▸ rmk3_locus_ne 0 (1 / 2) (by norm_num),
    hq₂ ▸ hq₃ ▸ rmk3_locus_ne 1 (1 / 2) (by norm_num),
    hq₂ ▸ hq₄ ▸ rmk3_locus_ne 0 1 (by norm_num),
    hq₃ ▸ hq₄ ▸ rmk3_locus_ne 0 1 (by norm_num)⟩

end Remark3NonUniqueness

end Papers.arxiv_2310_18337
