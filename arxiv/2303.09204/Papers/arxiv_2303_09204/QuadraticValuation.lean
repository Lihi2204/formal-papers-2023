module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09204.Defs
public import Papers.arxiv_2303_09204.QuadraticRoots

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Telescoping, Least Unbalanced Class, and Prime-Valuation Counting

This module formalizes the balanced telescoping identity (`main.tex:811-825`), existence of the
least unbalanced class `C₀` (`main.tex:826-862`), Conditions `(P1)`–`(P3)`, and the
prime-valuation counting theorem (`main.tex:920-1040` and Appendix B `main.tex:1206-1264`),
building on `QuadraticRoots.lean`.

## Main definitions and results

* `balanced_exists_poly_pair`: telescoping rational function in the balanced case.
* `unbalanced_exists_least_class`: existence of `(a₀, b₀)` with `a₀ ≥ 1` in the unbalanced case.
* `quadPhi`, `quadPhi_order_embedding`, `quadPhi_le_n_iff`: Conditions `(P2)`–`(P3)`.
* `sum_factorization_eq_count_quadPhi`, `unbalanced_valuation_ne_zero`: `v_p(u_n) ≠ 0`.
-/

public section

namespace Papers.arxiv_2303_09204

open Polynomial QuadraticAlgebra

/-! ### Balanced Case: Telescoping Rational Function (`main.tex:811-825`) -/

private theorem prod_linear_telescoping (b_f b_g : ℤ) (hb_f : b_f ≤ 0) (hb_g : b_g ≤ 0) :
    ∃ P Q : ℤ[X], P.eval 0 ≠ 0 ∧ (∀ n : ℕ, Q.eval (n : ℤ) ≠ 0) ∧
      (X + 1 - C b_f) * P.comp (X + 1) * Q = (X + 1 - C b_g) * Q.comp (X + 1) * P := by
  by_cases hle : b_g ≤ b_f
  · set m : ℕ := (b_f - b_g).toNat
    have hm : (m : ℤ) = b_f - b_g := Int.toNat_of_nonneg (by omega)
    refine ⟨∏ j ∈ Finset.Icc 1 m, (X + C ((j : ℤ) - b_f)), 1, ?_, ?_, ?_⟩
    · rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      omega
    · intro n; simp
    · simp only [Polynomial.one_comp, mul_one, Polynomial.prod_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      cases hm_eq : m with
      | zero =>
        have hbg : b_g = b_f := by omega
        subst hbg; simp
      | succ k =>
        have h1 : (X + 1 - C b_f) * ∏ j ∈ Finset.Icc 1 (k + 1), (X + 1 + C ((j : ℤ) - b_f)) =
            ∏ j ∈ Finset.Icc 0 (k + 1), (X + 1 + C ((j : ℤ) - b_f)) := by
          rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 0 ≤ k + 1),
            Finset.prod_insert (by simp)]
          simp [sub_eq_add_neg, add_assoc]
        have h2 : (X + 1 - C b_g) * ∏ j ∈ Finset.Icc 1 (k + 1), (X + C ((j : ℤ) - b_f)) =
            ∏ j ∈ Finset.Icc 1 (k + 2), (X + C ((j : ℤ) - b_f)) := by
          rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 2), mul_comm]
          congr 1
          have hsub : ((k + 2 : ℕ) : ℤ) - b_f = 1 - b_g := by omega
          rw [hsub, map_sub, map_one]; ring
        rw [h1, h2]
        refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _
          push_cast
          simp only [map_sub, map_add, map_one]
          ring
  · set r : ℕ := (b_g - b_f).toNat
    have hr : (r : ℤ) = b_g - b_f := Int.toNat_of_nonneg (by omega)
    have hr_pos : 1 ≤ r := by omega
    refine ⟨1, ∏ j ∈ Finset.range r, (X - C ((j : ℤ) + b_f)), by simp, ?_, ?_⟩
    · intro n
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hjr : j < r := Finset.mem_range.mp hj
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      omega
    · simp only [Polynomial.one_comp, mul_one, Polynomial.prod_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      have h1 : (X + 1 - C b_f) * ∏ j ∈ Finset.range r, (X - C ((j : ℤ) + b_f)) =
          (X + 1 - C b_g) * ∏ j ∈ Finset.range r, (X + 1 - C ((j : ℤ) + b_f)) := by
        have hlhs : ∏ j ∈ Finset.range r, (X - C ((j : ℤ) + b_f)) =
            (∏ j ∈ Finset.range (r - 1), (X - C ((j : ℤ) + b_f))) *
              (X + 1 - C b_g) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.prod_range_succ]
          congr 1
          have hsub : ((r - 1 : ℕ) : ℤ) + b_f = b_g - 1 := by omega
          rw [hsub, map_sub, map_one]; ring
        have hrhs : ∏ j ∈ Finset.range r, (X + 1 - C ((j : ℤ) + b_f)) =
            (X + 1 - C b_f) * ∏ j ∈ Finset.range (r - 1), (X - C ((j : ℤ) + b_f)) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.prod_range_succ']
          rw [mul_comm]
          congr 1
          · simp
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            push_cast
            simp only [map_add, map_one]
            ring
        rw [hlhs, hrhs]; ring
      exact h1

private theorem prod_quad_telescoping {β : ℤ} (hβ : ¬ IsSquare β) {a : ℤ} (ha : a ≠ 0)
    (b_f b_g : ℤ) :
    ∃ P Q : ℤ[X], P.eval 0 ≠ 0 ∧ (∀ n : ℕ, Q.eval (n : ℤ) ≠ 0) ∧
      (quadMinPoly β (quadToAlg β (a, b_f))).comp (X + 1) * P.comp (X + 1) * Q =
        (quadMinPoly β (quadToAlg β (a, b_g))).comp (X + 1) * Q.comp (X + 1) * P := by
  set A := QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2
  set α : A := quadToAlg β (a, b_f)
  set γ : A := quadToAlg β (a, b_g)
  have hq_shift : ∀ (z : A) (m : ℤ),
      (quadMinPoly β z).comp (X + C m) = quadMinPoly β (z - algebraMap ℤ A m) := by
    intro z m
    have hinj : Function.Injective (algebraMap ℤ A) := fun x y h ↦ by
      simpa only [A, eq_intCast, QuadraticAlgebra.re_intCast, Int.cast_id] using
        congrArg QuadraticAlgebra.re h
    apply Polynomial.map_injective (algebraMap ℤ A) hinj
    have hst : star (z - algebraMap ℤ A m) = star z - algebraMap ℤ A m := by
      rw [star_sub]; congr 1
      ext <;> simp [A, eq_intCast]
    dsimp only [A] at hst ⊢
    simp only [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      quadMinPoly_map, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, hst, map_sub]
    ring
  have hγ_eq : ∀ (m : ℤ), b_g = b_f - m → γ = α - algebraMap ℤ _ m := by
    intro m hm
    ext
    · simp [A, α, γ, quadToAlg_re, eq_intCast, hm]
    · simp [A, α, γ, quadToAlg_im, eq_intCast]
  by_cases hle : b_g ≤ b_f
  · set m : ℕ := (b_f - b_g).toNat
    have hm : (m : ℤ) = b_f - b_g := Int.toNat_of_nonneg (by omega)
    refine ⟨∏ j ∈ Finset.Icc 1 m, (quadMinPoly β α).comp (X + C (j : ℤ)), 1, ?_, ?_, ?_⟩
    · rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact quadMinPoly_eval_ne_zero_of_im_ne_zero hβ (by simpa [α, quadToAlg_im] using ha) (j : ℤ)
    · intro n; simp
    · simp only [Polynomial.one_comp, mul_one, Polynomial.prod_comp, Polynomial.comp_assoc,
        Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      have h1 : (quadMinPoly β α).comp (X + 1) *
          ∏ j ∈ Finset.Icc 1 m, (quadMinPoly β α).comp (X + 1 + C (j : ℤ)) =
          ∏ j ∈ Finset.Icc 0 m, (quadMinPoly β α).comp (X + C ((j + 1 : ℕ) : ℤ)) := by
        rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le m),
          Finset.prod_insert (by simp)]
        refine congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun j _ ↦ ?_)
        congr 1; push_cast; rw [map_add, map_one]; ring
      have h2 : (quadMinPoly β γ).comp (X + 1) *
          ∏ j ∈ Finset.Icc 1 m, (quadMinPoly β α).comp (X + C (j : ℤ)) =
          ∏ j ∈ Finset.Icc 1 (m + 1), (quadMinPoly β α).comp (X + C (j : ℤ)) := by
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), mul_comm]
        congr 1
        rw [hγ_eq (m : ℤ) (by omega), ← hq_shift α (m : ℤ), Polynomial.comp_assoc,
          Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
        congr 1; push_cast; rw [map_add, map_one]; ring
      rw [h1, h2]
      refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; rfl
  · set r : ℕ := (b_g - b_f).toNat
    have hr : (r : ℤ) = b_g - b_f := Int.toNat_of_nonneg (by omega)
    have hr_pos : 1 ≤ r := by omega
    refine ⟨1, ∏ j ∈ Finset.range r, (quadMinPoly β α).comp (X - C (j : ℤ)), by simp, ?_, ?_⟩
    · intro n
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact quadMinPoly_eval_ne_zero_of_im_ne_zero hβ (by simpa [α, quadToAlg_im] using ha) _
    · simp only [Polynomial.one_comp, mul_one, Polynomial.prod_comp, Polynomial.comp_assoc,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hlhs : ∏ j ∈ Finset.range r, (quadMinPoly β α).comp (X - C (j : ℤ)) =
          (∏ j ∈ Finset.range (r - 1), (quadMinPoly β α).comp (X - C (j : ℤ))) *
            (quadMinPoly β γ).comp (X + 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.prod_range_succ]
        congr 1
        rw [hγ_eq (-(r : ℤ)) (by omega), ← hq_shift α (-(r : ℤ)), Polynomial.comp_assoc,
          Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
        congr 1
        have hsub : -((r - 1 : ℕ) : ℤ) = 1 - (r : ℤ) := by omega
        rw [show X - C ((r - 1 : ℕ) : ℤ) = X + C (-((r - 1 : ℕ) : ℤ)) by
          rw [map_neg, sub_eq_add_neg], hsub, map_sub, map_one, map_neg]
        ring
      have hrhs : ∏ j ∈ Finset.range r, (quadMinPoly β α).comp (X + 1 - C (j : ℤ)) =
          (quadMinPoly β α).comp (X + 1) *
            ∏ j ∈ Finset.range (r - 1), (quadMinPoly β α).comp (X - C (j : ℤ)) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.prod_range_succ']
        rw [mul_comm]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          congr 1; push_cast; rw [map_add, map_one]; ring
      rw [hlhs, hrhs]; ring

private theorem factor_poly_by_sign {β : ℤ} (hβ : ¬ IsSquare β) {f : ℤ[X]}
    {roots : List (ℤ × ℤ)}
    (hfac : f.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (roots.map fun ab ↦ X - C (quadToAlg β ab)).prod) :
    f = ((roots.filter (fun p ↦ decide (p.1 = 0))).map fun ab ↦ X - C ab.2).prod *
      ((roots.filter (fun p ↦ decide (0 < p.1))).map fun ab ↦
        quadMinPoly β (quadToAlg β ab)).prod := by
  set A := QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2
  have hinj : Function.Injective (algebraMap ℤ A) := fun x y h ↦ by
    simpa only [A, eq_intCast, QuadraticAlgebra.re_intCast, Int.cast_id] using
      congrArg QuadraticAlgebra.re h
  apply Polynomial.map_injective (algebraMap ℤ A) hinj
  rw [hfac, Polynomial.map_mul, Polynomial.map_list_prod, Polynomial.map_list_prod,
    List.map_map, List.map_map]
  have hzero : ((roots.filter (fun p ↦ decide (p.1 = 0))).map
      (Polynomial.map (algebraMap ℤ A) ∘ fun ab ↦ X - C ab.2)).prod =
      ((Multiset.ofList (roots.filter (fun p ↦ decide (p.1 = 0)))).map
        fun ab ↦ X - C (quadToAlg β ab)).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe]
    congr 1
    refine Multiset.map_congr rfl fun ab hab ↦ ?_
    have ha0 : ab.1 = 0 := by simpa using (List.mem_filter.mp hab).2
    have hq : algebraMap ℤ A ab.2 = quadToAlg β ab := by
      ext
      · simp [A, eq_intCast, quadToAlg_re]
      · simp [A, eq_intCast, quadToAlg_im, ha0]
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hq]
  have hpos : ((roots.filter (fun p ↦ decide (0 < p.1))).map
      (Polynomial.map (algebraMap ℤ A) ∘ fun ab ↦ quadMinPoly β (quadToAlg β ab))).prod =
      ((Multiset.ofList (roots.filter (fun p ↦ decide (0 < p.1)))).map
        fun ab ↦ X - C (quadToAlg β ab)).prod *
      ((Multiset.ofList (roots.filter (fun p ↦ decide (p.1 < 0)))).map
        fun ab ↦ X - C (quadToAlg β ab)).prod := by
    have hneg_eq : Multiset.ofList (roots.filter (fun p ↦ decide (p.1 < 0))) =
        (Multiset.ofList (roots.filter (fun p ↦ decide (0 < p.1)))).map (quadConj β) := by
      have hinv := roots_star_invariant hβ hfac
      calc Multiset.ofList (roots.filter (fun p ↦ decide (p.1 < 0)))
          = (Multiset.ofList roots).filter (fun p ↦ p.1 < 0) := by
            simp [Multiset.filter_coe]
        _ = (Multiset.ofList (roots.map (quadConj β))).filter (fun p ↦ p.1 < 0) := by
            rw [hinv]
        _ = ((Multiset.ofList roots).map (quadConj β)).filter (fun p ↦ p.1 < 0) := by
            rw [← Multiset.map_coe]
        _ = ((Multiset.ofList roots).filter (fun p ↦ (quadConj β p).1 < 0)).map (quadConj β) := by
            rw [Multiset.filter_map]; rfl
        _ = ((Multiset.ofList roots).filter (fun p ↦ 0 < p.1)).map (quadConj β) := by
            congr 1; refine Multiset.filter_congr fun p _ ↦ ?_
            rw [quadConj_fst]; omega
        _ = (Multiset.ofList (roots.filter (fun p ↦ decide (0 < p.1)))).map (quadConj β) := by
            simp [Multiset.filter_coe]
    rw [hneg_eq, Multiset.map_map, ← Multiset.prod_map_mul, ← Multiset.prod_coe,
      ← Multiset.map_coe]
    congr 1
    refine Multiset.map_congr rfl fun ab _ ↦ ?_
    simp only [Function.comp_apply]
    dsimp only [A]
    rw [quadMinPoly_map, ← quadToAlg_quadConj]
  rw [hzero, hpos, ← mul_assoc, ← Multiset.prod_add, ← Multiset.prod_add,
    ← Multiset.map_add, ← Multiset.map_add, ← Multiset.prod_coe, ← Multiset.map_coe]
  congr 1; congr 1
  clear hfac hzero hpos
  induction roots with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    rcases lt_trichotomy x.1 0 with hlt | heq | hgt
    · have hne : x.1 ≠ 0 := hlt.ne
      have hng : ¬ (0 < x.1) := not_lt.mpr hlt.le
      simp only [hlt, hne, hng, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        ← Multiset.cons_coe, Multiset.add_cons]
      rw [ih]
    · simp only [heq, lt_self_iff_false, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        ← Multiset.cons_coe, Multiset.cons_add]
      rw [ih]
    · have hne : x.1 ≠ 0 := hgt.ne'
      have hnl : ¬ (x.1 < 0) := not_lt.mpr hgt.le
      simp only [hgt, hne, hnl, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        ← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
      rw [ih]

private theorem zip_telescoping {α : Type*} (L₁ L₂ : List α) (hlen : L₁.length = L₂.length)
    (F G : α → ℤ[X])
    (hstep : ∀ x y, x ∈ L₁ → y ∈ L₂ → (∃ P Q : ℤ[X], P.eval 0 ≠ 0 ∧
      (∀ n : ℕ, Q.eval (n : ℤ) ≠ 0) ∧
      (F x).comp (X + 1) * P.comp (X + 1) * Q = (G y).comp (X + 1) * Q.comp (X + 1) * P)) :
    ∃ P Q : ℤ[X], P.eval 0 ≠ 0 ∧ (∀ n : ℕ, Q.eval (n : ℤ) ≠ 0) ∧
      (L₁.map F).prod.comp (X + 1) * P.comp (X + 1) * Q =
        (L₂.map G).prod.comp (X + 1) * Q.comp (X + 1) * P := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => exact ⟨1, 1, by simp, fun _ ↦ by simp, by simp⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨P₁, Q₁, hP₁, hQ₁, hid₁⟩ := hstep x y List.mem_cons_self List.mem_cons_self
      obtain ⟨P₂, Q₂, hP₂, hQ₂, hid₂⟩ :=
        ih ys hlen fun a b ha hb ↦ hstep a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)
      refine ⟨P₁ * P₂, Q₁ * Q₂, ?_, ?_, ?_⟩
      · rw [Polynomial.eval_mul]; exact mul_ne_zero hP₁ hP₂
      · intro n; rw [Polynomial.eval_mul]; exact mul_ne_zero (hQ₁ n) (hQ₂ n)
      · simp only [List.map_cons, List.prod_cons, Polynomial.mul_comp]
        calc (F x).comp (X + 1) * (xs.map F).prod.comp (X + 1) *
              (P₁.comp (X + 1) * P₂.comp (X + 1)) * (Q₁ * Q₂)
            = ((F x).comp (X + 1) * P₁.comp (X + 1) * Q₁) *
                ((xs.map F).prod.comp (X + 1) * P₂.comp (X + 1) * Q₂) := by ring
          _ = ((G y).comp (X + 1) * Q₁.comp (X + 1) * P₁) *
                ((ys.map G).prod.comp (X + 1) * Q₂.comp (X + 1) * P₂) := by rw [hid₁, hid₂]
          _ = (G y).comp (X + 1) * (ys.map G).prod.comp (X + 1) *
                (Q₁.comp (X + 1) * Q₂.comp (X + 1)) * (P₁ * P₂) := by ring

/-- **Balanced case rational-function identity (`main.tex:811-825`)**: if every `ℤ`-shift root
class of `f` and `g` is balanced and `f, g` have no positive integer roots, then there exist
polynomials `P, Q ∈ ℤ[X]` with `Q(n) ≠ 0` for all `n ∈ ℕ`, `P(0) = Q(0)`, and
`f(X + 1) P(X + 1) Q(X) = g(X + 1) Q(X + 1) P(X)` (so `u_n = u_0 * P(n) / Q(n)` for all `n`). -/
theorem balanced_exists_poly_pair {β : ℤ} (hβ : ¬ IsSquare β) {f g : ℤ[X]}
    {rootsF rootsG : List (ℤ × ℤ)}
    (hf : f.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (rootsF.map fun ab ↦ X - C (quadToAlg β ab)).prod)
    (hg : g.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (rootsG.map fun ab ↦ X - C (quadToAlg β ab)).prod)
    (hnoF : ∀ ab ∈ rootsF, ¬ (ab.1 = 0 ∧ 0 < ab.2))
    (hnoG : ∀ ab ∈ rootsG, ¬ (ab.1 = 0 ∧ 0 < ab.2))
    (hbal : ∀ a : ℤ, IsClassBalanced rootsF rootsG a) :
    ∃ P Q : ℤ[X], Q ≠ 0 ∧ (∀ n : ℕ, Q.eval (n : ℤ) ≠ 0) ∧ P.eval 0 = Q.eval 0 ∧
      f.comp (X + 1) * P.comp (X + 1) * Q = g.comp (X + 1) * Q.comp (X + 1) * P := by
  have hf_fac := factor_poly_by_sign hβ hf
  have hg_fac := factor_poly_by_sign hβ hg
  -- Step 1: rational integer roots (a = 0)
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hid₀⟩ :=
    zip_telescoping (rootsF.filter (fun p ↦ decide (p.1 = 0)))
      (rootsG.filter (fun p ↦ decide (p.1 = 0))) ((isClassBalanced_iff rootsF rootsG 0).mp (hbal 0))
      (fun ab ↦ X - C ab.2) (fun ab ↦ X - C ab.2) (by
        intro x y hx hy
        have hx0 : x.1 = 0 := by simpa using (List.mem_filter.mp hx).2
        have hy0 : y.1 = 0 := by simpa using (List.mem_filter.mp hy).2
        have hxb : x.2 ≤ 0 := by
          have := hnoF x (List.mem_filter.mp hx).1; omega
        have hyb : y.2 ≤ 0 := by
          have := hnoG y (List.mem_filter.mp hy).1; omega
        simpa [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp] using
          prod_linear_telescoping x.2 y.2 hxb hyb)
  -- Step 2: positive-a quadratic classes grouped by a ∈ Finset of positive a's
  set As : Finset ℤ := ((rootsF.filter (fun p ↦ decide (0 < p.1))).map Prod.fst).toFinset
  have hAs_pos : ∀ a ∈ As, 0 < a := fun a ha ↦ by
    simp only [As, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    rcases ha with ⟨p, ⟨_, hp⟩, rfl⟩; exact hp
  have hgroup : ∀ (L : List (ℤ × ℤ)),
      (∀ ab ∈ L, 0 < ab.1 → ab.1 ∈ As) →
      ((L.filter (fun p ↦ decide (0 < p.1))).map fun ab ↦ quadMinPoly β (quadToAlg β ab)).prod =
      ∏ a ∈ As, ((L.filter (fun p ↦ decide (p.1 = a))).map fun ab ↦
        quadMinPoly β (quadToAlg β ab)).prod := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hAs
      have ih' := ih fun ab hab ↦ hAs ab (List.mem_cons_of_mem _ hab)
      by_cases hpos : 0 < x.1
      · have hxAs : x.1 ∈ As := hAs x List.mem_cons_self hpos
        simp only [List.filter_cons, hpos, decide_true, ↓reduceIte, List.map_cons, List.prod_cons,
          ih']
        rw [← Finset.mul_prod_erase As _ hxAs, ← Finset.mul_prod_erase As _ hxAs]
        simp only [decide_true, ↓reduceIte, List.map_cons, List.prod_cons]
        have herase : ∏ a ∈ As.erase x.1, (((if decide (x.1 = a) then x :: xs.filter
              (fun p ↦ decide (p.1 = a)) else xs.filter (fun p ↦ decide (p.1 = a))).map
              fun ab ↦ quadMinPoly β (quadToAlg β ab)).prod) =
            ∏ a ∈ As.erase x.1, ((xs.filter (fun p ↦ decide (p.1 = a))).map
              fun ab ↦ quadMinPoly β (quadToAlg β ab)).prod := by
          refine Finset.prod_congr rfl fun a ha ↦ ?_
          have hne : x.1 ≠ a := (Finset.ne_of_mem_erase ha).symm
          simp [hne]
        rw [herase]; ring
      · simp only [List.filter_cons, hpos, decide_false, Bool.false_eq_true, ↓reduceIte, ih']
        refine Finset.prod_congr rfl fun a ha ↦ ?_
        have ha_pos := hAs_pos a ha
        have hne : x.1 ≠ a := by omega
        simp [hne]
  have hAs_G : ∀ ab ∈ rootsG, 0 < ab.1 → ab.1 ∈ As := by
    intro ab hab hpos
    have hcnt : 0 < (rootsG.filter (fun p ↦ decide (p.1 = ab.1))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hab, by simp⟩)
    rw [← (isClassBalanced_iff rootsF rootsG ab.1).mp (hbal ab.1)] at hcnt
    obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos hcnt
    have hpF := (List.mem_filter.mp hp).1
    have hpa : p.1 = ab.1 := by simpa using (List.mem_filter.mp hp).2
    simp only [As, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨p, ⟨hpF, hpa ▸ hpos⟩, hpa⟩
  have hAs_F : ∀ ab ∈ rootsF, 0 < ab.1 → ab.1 ∈ As := by
    intro ab hab hpos
    simp only [As, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨ab, ⟨hab, hpos⟩, rfl⟩
  have hpos_step : ∀ S : Finset ℤ, (∀ a ∈ S, 0 < a) →
      ∃ P Q : ℤ[X], P.eval 0 ≠ 0 ∧ (∀ n : ℕ, Q.eval (n : ℤ) ≠ 0) ∧
        (∏ a ∈ S, ((rootsF.filter (fun p ↦ decide (p.1 = a))).map fun ab ↦
            quadMinPoly β (quadToAlg β ab)).prod).comp (X + 1) * P.comp (X + 1) * Q =
        (∏ a ∈ S, ((rootsG.filter (fun p ↦ decide (p.1 = a))).map fun ab ↦
            quadMinPoly β (quadToAlg β ab)).prod).comp (X + 1) * Q.comp (X + 1) * P := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨1, 1, by simp, fun _ ↦ by simp, by simp⟩
    | @insert a S haS ih =>
      intro hposS
      have ha_pos : 0 < a := hposS a (Finset.mem_insert_self a S)
      obtain ⟨Pa, Qa, hPa, hQa, hida⟩ :=
        zip_telescoping (rootsF.filter (fun p ↦ decide (p.1 = a)))
          (rootsG.filter (fun p ↦ decide (p.1 = a)))
          ((isClassBalanced_iff rootsF rootsG a).mp (hbal a))
          (fun ab ↦ quadMinPoly β (quadToAlg β ab)) (fun ab ↦ quadMinPoly β (quadToAlg β ab)) (by
            intro x y hx hy
            have hxa : x.1 = a := by simpa using (List.mem_filter.mp hx).2
            have hya : y.1 = a := by simpa using (List.mem_filter.mp hy).2
            have hx' : x = (a, x.2) := Prod.ext hxa rfl
            have hy' : y = (a, y.2) := Prod.ext hya rfl
            rw [hx', hy']
            exact prod_quad_telescoping hβ ha_pos.ne' x.2 y.2)
      obtain ⟨Ps, Qs, hPs, hQs, hids⟩ :=
        ih fun b hb ↦ hposS b (Finset.mem_insert_of_mem hb)
      refine ⟨Pa * Ps, Qa * Qs, ?_, ?_, ?_⟩
      · rw [Polynomial.eval_mul]; exact mul_ne_zero hPa hPs
      · intro n; rw [Polynomial.eval_mul]; exact mul_ne_zero (hQa n) (hQs n)
      · rw [Finset.prod_insert haS, Finset.prod_insert haS, Polynomial.mul_comp,
          Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp]
        calc _ = (((rootsF.filter (fun p ↦ decide (p.1 = a))).map
                  (fun ab ↦ quadMinPoly β (quadToAlg β ab))).prod.comp (X + 1) *
                  Pa.comp (X + 1) * Qa) *
                ((∏ b ∈ S, ((rootsF.filter (fun p ↦ decide (p.1 = b))).map
                  (fun ab ↦ quadMinPoly β (quadToAlg β ab))).prod).comp (X + 1) *
                  Ps.comp (X + 1) * Qs) := by ring
          _ = (((rootsG.filter (fun p ↦ decide (p.1 = a))).map
                  (fun ab ↦ quadMinPoly β (quadToAlg β ab))).prod.comp (X + 1) *
                  Qa.comp (X + 1) * Pa) *
                ((∏ b ∈ S, ((rootsG.filter (fun p ↦ decide (p.1 = b))).map
                  (fun ab ↦ quadMinPoly β (quadToAlg β ab))).prod).comp (X + 1) *
                  Qs.comp (X + 1) * Ps) := by rw [hida, hids]
          _ = _ := by ring
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hid₁⟩ := hpos_step As hAs_pos
  set Pall := P₀ * P₁
  set Qall := Q₀ * Q₁
  have hPall0 : Pall.eval 0 ≠ 0 := by rw [Polynomial.eval_mul]; exact mul_ne_zero hP₀ hP₁
  have hQall_ne : ∀ n : ℕ, Qall.eval (n : ℤ) ≠ 0 := fun n ↦ by
    rw [Polynomial.eval_mul]; exact mul_ne_zero (hQ₀ n) (hQ₁ n)
  have hid_all : f.comp (X + 1) * Pall.comp (X + 1) * Qall =
      g.comp (X + 1) * Qall.comp (X + 1) * Pall := by
    set f0 := ((rootsF.filter (fun p ↦ decide (p.1 = 0))).map fun ab ↦ X - C ab.2).prod
    set g0 := ((rootsG.filter (fun p ↦ decide (p.1 = 0))).map fun ab ↦ X - C ab.2).prod
    set f1 := ∏ a ∈ As, ((rootsF.filter (fun p ↦ decide (p.1 = a))).map
      fun ab ↦ quadMinPoly β (quadToAlg β ab)).prod
    set g1 := ∏ a ∈ As, ((rootsG.filter (fun p ↦ decide (p.1 = a))).map
      fun ab ↦ quadMinPoly β (quadToAlg β ab)).prod
    have hf' : f = f0 * f1 := by rw [hf_fac, hgroup rootsF hAs_F]
    have hg' : g = g0 * g1 := by rw [hg_fac, hgroup rootsG hAs_G]
    rw [hf', hg']
    simp only [Pall, Qall, Polynomial.mul_comp]
    calc (f0.comp (X + 1) * f1.comp (X + 1)) * (P₀.comp (X + 1) * P₁.comp (X + 1)) * (Q₀ * Q₁)
        = (f0.comp (X + 1) * P₀.comp (X + 1) * Q₀) * (f1.comp (X + 1) * P₁.comp (X + 1) * Q₁) := by
          ring
      _ = (g0.comp (X + 1) * Q₀.comp (X + 1) * P₀) * (g1.comp (X + 1) * Q₁.comp (X + 1) * P₁) := by
          rw [hid₀, hid₁]
      _ = (g0.comp (X + 1) * g1.comp (X + 1)) * (Q₀.comp (X + 1) * Q₁.comp (X + 1)) * (P₀ * P₁) :=
          by ring
  refine ⟨C (Qall.eval 0) * Pall, C (Pall.eval 0) * Qall, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero] at this
    exact mul_ne_zero hPall0 (hQall_ne 0) this
  · intro n
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero hPall0 (hQall_ne n)
  · simp [mul_comm]
  · simp only [Polynomial.mul_comp, Polynomial.C_comp]
    calc f.comp (X + 1) * (C (Qall.eval 0) * Pall.comp (X + 1)) * (C (Pall.eval 0) * Qall)
        = C (Qall.eval 0) * C (Pall.eval 0) * (f.comp (X + 1) * Pall.comp (X + 1) * Qall) := by
          ring
      _ = C (Qall.eval 0) * C (Pall.eval 0) * (g.comp (X + 1) * Qall.comp (X + 1) * Pall) := by
          rw [hid_all]
      _ = g.comp (X + 1) * (C (Pall.eval 0) * Qall.comp (X + 1)) * (C (Qall.eval 0) * Pall) := by
          ring

/-! ### Unbalanced Case: Existence of Least Unbalanced Class `C₀` (`main.tex:826-862`) -/

private theorem filter_conj_length {β : ℤ} (hβ : ¬ IsSquare β) {f : ℤ[X]} {roots : List (ℤ × ℤ)}
    (hfac : f.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (roots.map fun ab ↦ X - C (quadToAlg β ab)).prod) (a : ℤ) :
    (roots.filter (fun p ↦ decide (p.1 = -a))).length =
      (roots.filter (fun p ↦ decide (p.1 = a))).length := by
  have hinv := roots_star_invariant hβ hfac
  have h1 : Multiset.ofList (roots.filter (fun p ↦ decide (p.1 = -a))) =
      (Multiset.ofList (roots.filter (fun p ↦ decide (p.1 = a)))).map (quadConj β) := by
    calc Multiset.ofList (roots.filter (fun p ↦ decide (p.1 = -a)))
        = (Multiset.ofList roots).filter (fun p ↦ p.1 = -a) := by simp [Multiset.filter_coe]
      _ = (Multiset.ofList (roots.map (quadConj β))).filter (fun p ↦ p.1 = -a) := by rw [hinv]
      _ = ((Multiset.ofList roots).map (quadConj β)).filter (fun p ↦ p.1 = -a) := by
          rw [← Multiset.map_coe]
      _ = ((Multiset.ofList roots).filter (fun p ↦ (quadConj β p).1 = -a)).map (quadConj β) := by
          rw [Multiset.filter_map]; rfl
      _ = ((Multiset.ofList roots).filter (fun p ↦ p.1 = a)).map (quadConj β) := by
          congr 1; refine Multiset.filter_congr fun p _ ↦ ?_
          rw [quadConj_fst]; omega
      _ = (Multiset.ofList (roots.filter (fun p ↦ decide (p.1 = a)))).map (quadConj β) := by
          simp [Multiset.filter_coe]
  have hc := congrArg Multiset.card h1
  simpa using hc

/-- **Existence of the least unbalanced class `C₀` (`main.tex:826-862`)**: when `f` and `g` have the
same degree (`rootsF.length = rootsG.length`) and some `ℤ`-shift class is unbalanced, there exists
a positive integer `a₀ ≥ 1` and an integer `b₀` (the greatest `b` in class `a₀`) such that
`{α ∈ R : α ≼ a₀ θ + b₀}` is unbalanced. -/
theorem unbalanced_exists_least_class {β : ℤ} (hβ : ¬ IsSquare β) {f g : ℤ[X]}
    {rootsF rootsG : List (ℤ × ℤ)}
    (hf : f.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (rootsF.map fun ab ↦ X - C (quadToAlg β ab)).prod)
    (hg : g.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (rootsG.map fun ab ↦ X - C (quadToAlg β ab)).prod)
    (hlen : rootsF.length = rootsG.length)
    (hunbal : ∃ a : ℤ, ¬ IsClassBalanced rootsF rootsG a) :
    ∃ (a₀ : ℕ) (b₀ : ℤ), 1 ≤ a₀ ∧
      (∀ ab ∈ rootsF ++ rootsG, ab.1 = (a₀ : ℤ) → ab.2 ≤ b₀) ∧
      (rootsF.filter (fun ab ↦ quadOrderLe ab ((a₀ : ℤ), b₀))).length ≠
        (rootsG.filter (fun ab ↦ quadOrderLe ab ((a₀ : ℤ), b₀))).length := by
  have hex_pos : ∃ a : ℕ, 1 ≤ a ∧ ¬ IsClassBalanced rootsF rootsG (a : ℤ) := by
    obtain ⟨a, ha⟩ := hunbal
    by_cases ha0 : a = 0
    · subst ha0
      -- Since total lengths match and class 0 is unbalanced, some nonzero class is unbalanced.
      by_contra hnone
      push Not at hnone
      have hall_nz : ∀ c : ℤ, c ≠ 0 → IsClassBalanced rootsF rootsG c := by
        intro c hc
        by_cases hcpos : 0 < c
        · have h1 := hnone c.toNat (by omega)
          rwa [Int.toNat_of_nonneg hcpos.le] at h1
        · have h1 := hnone (-c).toNat (by omega)
          rw [Int.toNat_of_nonneg (by omega)] at h1
          rw [isClassBalanced_iff] at h1 ⊢
          rw [← filter_conj_length hβ hf (-c), ← filter_conj_length hβ hg (-c), neg_neg] at h1
          exact h1
      set S : Finset ℤ := ((rootsF ++ rootsG).map Prod.fst).toFinset ∪ {0}
      have hsum_len : ∀ L : List (ℤ × ℤ), (∀ p ∈ L, p.1 ∈ S) →
          L.length = ∑ c ∈ S, (L.filter (fun p ↦ decide (p.1 = c))).length := by
        intro L hLS
        induction L with
        | nil => simp
        | cons x xs ih =>
          rw [List.length_cons, ih (fun p hp ↦ hLS p (List.mem_cons_of_mem _ hp))]
          have hmem : x.1 ∈ S := hLS x List.mem_cons_self
          have hstep : ∀ c ∈ S,
              ((x :: xs).filter (fun p ↦ decide (p.1 = c))).length =
                (xs.filter (fun p ↦ decide (p.1 = c))).length + if x.1 = c then 1 else 0 := by
            intro c _
            by_cases hxc : x.1 = c <;> simp [hxc]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq S x.1]
          simp only [hmem, ↓reduceIte]
      have hLF := hsum_len rootsF (fun p hp ↦ Finset.mem_union_left _
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, List.mem_append_left _ hp, rfl⟩)))
      have hLG := hsum_len rootsG (fun p hp ↦ Finset.mem_union_left _
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, List.mem_append_right _ hp, rfl⟩)))
      have h0S : (0 : ℤ) ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self 0)
      rw [← Finset.add_sum_erase S _ h0S] at hLF hLG
      have herase : ∑ c ∈ S.erase 0, (rootsF.filter (fun p ↦ decide (p.1 = c))).length =
          ∑ c ∈ S.erase 0, (rootsG.filter (fun p ↦ decide (p.1 = c))).length :=
        Finset.sum_congr rfl fun c hc ↦
          (isClassBalanced_iff rootsF rootsG c).mp (hall_nz c (Finset.ne_of_mem_erase hc))
      apply ha
      rw [isClassBalanced_iff]
      omega
    · by_cases hapos : 0 < a
      · exact ⟨a.toNat, by omega, by rwa [Int.toNat_of_nonneg hapos.le]⟩
      · refine ⟨(-a).toNat, by omega, ?_⟩
        rw [Int.toNat_of_nonneg (by omega)]
        intro hbal
        apply ha
        rw [isClassBalanced_iff] at hbal ⊢
        rw [← filter_conj_length hβ hf (-a), ← filter_conj_length hβ hg (-a), neg_neg] at hbal
        exact hbal
  classical
  let a₀ : ℕ := Nat.find hex_pos
  have ha₀_spec : 1 ≤ a₀ ∧ ¬ IsClassBalanced rootsF rootsG (a₀ : ℤ) := Nat.find_spec hex_pos
  have ha₀_min : ∀ k : ℕ, 1 ≤ k → k < a₀ → IsClassBalanced rootsF rootsG (k : ℤ) := by
    intro k hk1 hklt
    have hnot := Nat.find_min hex_pos hklt
    push Not at hnot
    exact hnot hk1
  set bs : List ℤ := ((rootsF ++ rootsG).filter (fun ab ↦ decide (ab.1 = (a₀ : ℤ)))).map Prod.snd
  set b₀ : ℤ := bs.foldr max 0
  have hb₀_ge : ∀ ab ∈ rootsF ++ rootsG, ab.1 = (a₀ : ℤ) → ab.2 ≤ b₀ := by
    intro ab hab h1
    have hmem : ab.2 ∈ bs :=
      List.mem_map.mpr ⟨ab, List.mem_filter.mpr ⟨hab, by simp [h1]⟩, rfl⟩
    have hfold : ∀ (L : List ℤ) (x : ℤ), x ∈ L → x ≤ L.foldr max 0 := by
      intro L x hx
      induction L with
      | nil => simp at hx
      | cons y ys ih =>
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact le_max_left _ _
        · exact le_trans (ih hxs) (le_max_right _ _)
    exact hfold bs ab.2 hmem
  have hle_split : ∀ L : List (ℤ × ℤ), (∀ ab ∈ L, ab.1 = (a₀ : ℤ) → ab.2 ≤ b₀) →
      (L.filter (fun ab ↦ quadOrderLe ab ((a₀ : ℤ), b₀))).length =
        ∑ k ∈ Finset.Icc 1 a₀, (L.filter (fun ab ↦ decide (ab.1 = (k : ℤ)))).length := by
    intro L hLb
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.filter_cons]
      have hih := ih fun ab hab ↦ hLb ab (List.mem_cons_of_mem _ hab)
      have hstep : ∀ k ∈ Finset.Icc 1 a₀,
          ((x :: xs).filter (fun ab ↦ decide (ab.1 = (k : ℤ)))).length =
            (xs.filter (fun ab ↦ decide (ab.1 = (k : ℤ)))).length +
              if x.1 = (k : ℤ) then 1 else 0 := by
        intro k _
        by_cases hxk : x.1 = (k : ℤ) <;> simp [hxk]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← hih]
      by_cases hord : quadOrderLe x ((a₀ : ℤ), b₀) = true
      · simp only [hord, ↓reduceIte, List.length_cons]
        have hxrange : 1 ≤ x.1 ∧ x.1 ≤ (a₀ : ℤ) := by
          rw [quadOrderLe_iff] at hord
          rcases hord with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
        have hxmem : x.1.toNat ∈ Finset.Icc 1 a₀ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hsum1 : ∑ k ∈ Finset.Icc 1 a₀, (if x.1 = (k : ℤ) then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single x.1.toNat]
          · have hxeq : x.1 = (x.1.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
            exact ite_eq_left_iff.mpr fun h ↦ absurd hxeq h
          · intro k _ hne
            have hne' : x.1 ≠ (k : ℤ) := by omega
            simp only [hne', ↓reduceIte]
          · intro h; exact absurd hxmem h
        omega
      · simp only [Bool.not_eq_true] at hord
        simp only [hord, Bool.false_eq_true, ↓reduceIte]
        have hnot_range : ¬ (1 ≤ x.1 ∧ x.1 ≤ (a₀ : ℤ)) := by
          rintro ⟨h1, h2⟩
          have htrue : quadOrderLe x ((a₀ : ℤ), b₀) = true := by
            rw [quadOrderLe_iff]
            rcases eq_or_lt_of_le h2 with heq | hlt
            · exact Or.inr (Or.inr (Or.inr ⟨heq, hLb x List.mem_cons_self heq⟩))
            · exact Or.inr (Or.inl ⟨by omega, hlt⟩)
          rw [hord] at htrue; exact Bool.noConfusion htrue
        have hsum0 : ∑ k ∈ Finset.Icc 1 a₀, (if x.1 = (k : ℤ) then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk' := Finset.mem_Icc.mp hk
          have hne' : x.1 ≠ (k : ℤ) := by omega
          simp only [hne', ↓reduceIte]
        omega
  refine ⟨a₀, b₀, ha₀_spec.1, hb₀_ge, ?_⟩
  rw [hle_split rootsF (fun ab hab ↦ hb₀_ge ab (List.mem_append_left _ hab)),
    hle_split rootsG (fun ab hab ↦ hb₀_ge ab (List.mem_append_right _ hab))]
  have hsub_add : a₀ = (a₀ - 1) + 1 := by omega
  conv_lhs => rw [hsub_add, Finset.sum_Icc_succ_top (by omega : 1 ≤ (a₀ - 1) + 1)]
  conv_rhs => rw [hsub_add, Finset.sum_Icc_succ_top (by omega : 1 ≤ (a₀ - 1) + 1)]
  have hprev : ∑ k ∈ Finset.Icc 1 (a₀ - 1), (rootsF.filter (fun ab ↦ decide (ab.1 =
    (k : ℤ)))).length =
      ∑ k ∈ Finset.Icc 1 (a₀ - 1), (rootsG.filter (fun ab ↦ decide (ab.1 = (k : ℤ)))).length :=
    Finset.sum_congr rfl fun k hk ↦ (isClassBalanced_iff rootsF rootsG (k : ℤ)).mp
      (ha₀_min k (Finset.mem_Icc.mp hk).1 (by have := (Finset.mem_Icc.mp hk).2; omega))
  have hne : (rootsF.filter (fun ab ↦ decide (ab.1 = (a₀ : ℤ)))).length ≠
      (rootsG.filter (fun ab ↦ decide (ab.1 = (a₀ : ℤ)))).length := by
    intro heq
    exact ha₀_spec.2 ((isClassBalanced_iff rootsF rootsG (a₀ : ℤ)).mpr heq)
  rw [← hsub_add]
  omega

/-! ### Conditions `(P1)`–`(P3)` and Prime-Valuation Counting (`main.tex:920-1040`) -/

/-- The map `φ : ℤ × ℤ → ℤ` from Condition `(P2)` (`main.tex:929-935`):
`φ(a θ + b) = a θ' + b` if `a > 0`, and `a θ' + b + p` if `a ≤ 0`. -/
def quadPhi (p θ' : ℕ) (ab : ℤ × ℤ) : ℤ :=
  if 0 < ab.1 then ab.1 * (θ' : ℤ) + ab.2 else ab.1 * (θ' : ℤ) + ab.2 + (p : ℤ)

/-- Formula for `quadPhi` when `a > 0`. -/
theorem quadPhi_of_pos {p θ' : ℕ} {ab : ℤ × ℤ} (h : 0 < ab.1) :
    quadPhi p θ' ab = ab.1 * (θ' : ℤ) + ab.2 := by
  simp [quadPhi, h]

/-- Formula for `quadPhi` when `a ≤ 0`. -/
theorem quadPhi_of_nonpos {p θ' : ℕ} {ab : ℤ × ℤ} (h : ab.1 ≤ 0) :
    quadPhi p θ' ab = ab.1 * (θ' : ℤ) + ab.2 + (p : ℤ) := by
  have hnot : ¬ (0 < ab.1) := not_lt.mpr h
  simp [quadPhi, hnot]

/-- **Condition `(P2)` (`main.tex:929-935`, `981-995`)**: under `3 M < θ'`, `4 M θ' ≤ p`, and
coord bounds `|a|, |b| ≤ M` with no positive integer roots, `quadPhi p θ'` maps roots into
`{1, …, p}` (and nonzero roots into `{1, …, p - 1}`) and strictly preserves `quadOrderLt`. -/
theorem quadPhi_order_embedding {M p θ' : ℕ} (hM : 1 ≤ M)
    (hθ_lo : 3 * M < θ') (hθ_hi : 4 * M * θ' ≤ p) :
    (∀ ab : ℤ × ℤ, ab.1.natAbs ≤ M → ab.2.natAbs ≤ M → ¬ (ab.1 = 0 ∧ 0 < ab.2) →
      1 ≤ quadPhi p θ' ab ∧ quadPhi p θ' ab ≤ (p : ℤ) ∧
        (ab ≠ (0, 0) → quadPhi p θ' ab < (p : ℤ))) ∧
    (∀ x y : ℤ × ℤ, x.1.natAbs ≤ M → x.2.natAbs ≤ M → y.1.natAbs ≤ M → y.2.natAbs ≤ M →
      quadOrderLt x y = true → quadPhi p θ' x < quadPhi p θ' y) := by
  have hM_lt_θ : (M : ℤ) < (θ' : ℤ) := by omega
  constructor
  · intro ab ha hb hno
    unfold quadPhi
    by_cases hpos : 0 < ab.1
    · simp only [hpos, ↓reduceIte]
      have ha1 : 1 ≤ ab.1 := by omega
      have haM : ab.1 ≤ (M : ℤ) := by omega
      have hblo : -(M : ℤ) ≤ ab.2 := by omega
      have hbhi : ab.2 ≤ (M : ℤ) := by omega
      have h1 : (θ' : ℤ) ≤ ab.1 * (θ' : ℤ) := by nlinarith
      have h2 : ab.1 * (θ' : ℤ) ≤ (M : ℤ) * (θ' : ℤ) := by nlinarith
      have h4p : 4 * (M : ℤ) * (θ' : ℤ) ≤ (p : ℤ) := by exact_mod_cast hθ_hi
      refine ⟨by linarith, by nlinarith, fun _ ↦ by nlinarith⟩
    · simp only [hpos, ↓reduceIte]
      have halo : -(M : ℤ) ≤ ab.1 := by omega
      have hblo : -(M : ℤ) ≤ ab.2 := by omega
      have hbhi : ab.2 ≤ (M : ℤ) := by omega
      have h1 : -(M : ℤ) * (θ' : ℤ) ≤ ab.1 * (θ' : ℤ) := by nlinarith
      have h4p : 4 * (M : ℤ) * (θ' : ℤ) ≤ (p : ℤ) := by exact_mod_cast hθ_hi
      have hle_p : ab.1 * (θ' : ℤ) + ab.2 + (p : ℤ) ≤ (p : ℤ) := by
        by_cases ha0 : ab.1 = 0
        · have : ab.2 ≤ 0 := by omega
          rw [ha0]; linarith
        · have : ab.1 ≤ -1 := by omega
          nlinarith
      refine ⟨by nlinarith, hle_p, fun hne ↦ ?_⟩
      by_cases ha0 : ab.1 = 0
      · have : ab.2 < 0 := by
          have hle0 : ab.2 ≤ 0 := by omega
          have hne0 : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext ha0 h0)
          omega
        rw [ha0]; linarith
      · have : ab.1 ≤ -1 := by omega
        nlinarith
  · intro x y hx1 hx2 hy1 hy2 hlt
    rw [quadOrderLt_iff] at hlt
    unfold quadPhi
    have h4p : 4 * (M : ℤ) * (θ' : ℤ) ≤ (p : ℤ) := by exact_mod_cast hθ_hi
    have hx1_lo : -(M : ℤ) ≤ x.1 := by omega
    have hx1_hi : x.1 ≤ (M : ℤ) := by omega
    have hx2_lo : -(M : ℤ) ≤ x.2 := by omega
    have hx2_hi : x.2 ≤ (M : ℤ) := by omega
    have hy1_lo : -(M : ℤ) ≤ y.1 := by omega
    have hy1_hi : y.1 ≤ (M : ℤ) := by omega
    have hy2_lo : -(M : ℤ) ≤ y.2 := by omega
    have hy2_hi : y.2 ≤ (M : ℤ) := by omega
    rcases hlt with ⟨hy0, hx0⟩ | ⟨hx0, hxy⟩ | ⟨hxy, hy0⟩ | ⟨hxy1, hxy2⟩
    · have hny : ¬ (0 < y.1) := by omega
      simp only [hx0, hny, ↓reduceIte]
      have h1 : x.1 * (θ' : ℤ) ≤ (M : ℤ) * (θ' : ℤ) := by nlinarith
      have h2 : -(M : ℤ) * (θ' : ℤ) ≤ y.1 * (θ' : ℤ) := by nlinarith
      nlinarith
    · have hy0 : 0 < y.1 := by omega
      simp only [hx0, hy0, ↓reduceIte]
      have hdiff : x.1 + 1 ≤ y.1 := by omega
      nlinarith
    · have hnx : ¬ (0 < x.1) := by omega
      have hny : ¬ (0 < y.1) := by omega
      simp only [hnx, hny, ↓reduceIte]
      have hdiff : x.1 + 1 ≤ y.1 := by omega
      nlinarith
    · by_cases hx0 : 0 < x.1
      · have hy0 : 0 < y.1 := hxy1 ▸ hx0
        simp only [hy0, ↓reduceIte, hxy1]; linarith
      · have hny : ¬ (0 < y.1) := hxy1 ▸ hx0
        simp only [hny, ↓reduceIte, hxy1]; linarith

/-- **Condition `(P3)` equivalence (`main.tex:997-1005`)**: under
`(a₀ + 1/3) θ' ≤ n ≤ (a₀ + 2/3) θ'` and `3 M < θ'`, `4 M θ' ≤ p`, `3 M n < p`, a root `ab`
satisfies `1 ≤ φ(ab) ≤ n` if and only if `ab ≼ (a₀, b₀)`. -/
theorem quadPhi_le_n_iff {M a₀ n p θ' : ℕ} {b₀ : ℤ} (hM : 1 ≤ M) (ha₀ : 1 ≤ a₀)
    (hθ_lo : 3 * M < θ') (hθ_hi : 4 * M * θ' ≤ p) (hp_n : 3 * M * n < p)
    (hineq1 : (3 * a₀ + 1) * θ' ≤ 3 * n) (hineq2 : 3 * n ≤ (3 * a₀ + 2) * θ')
    {ab : ℤ × ℤ} (ha : ab.1.natAbs ≤ M) (hb : ab.2.natAbs ≤ M)
    (hno : ¬ (ab.1 = 0 ∧ 0 < ab.2)) (hb₀_max : ab.1 = (a₀ : ℤ) → ab.2 ≤ b₀) :
    (1 ≤ quadPhi p θ' ab ∧ quadPhi p θ' ab ≤ (n : ℤ)) ↔
      quadOrderLe ab ((a₀ : ℤ), b₀) = true := by
  have h1le := (quadPhi_order_embedding hM hθ_lo hθ_hi).1 ab ha hb hno
  have h3M : 3 * (M : ℤ) < (θ' : ℤ) := by exact_mod_cast hθ_lo
  have h4p : 4 * (M : ℤ) * (θ' : ℤ) ≤ (p : ℤ) := by exact_mod_cast hθ_hi
  have h3Mn : 3 * (M : ℤ) * (n : ℤ) < (p : ℤ) := by exact_mod_cast hp_n
  have hlo : (3 * (a₀ : ℤ) + 1) * (θ' : ℤ) ≤ 3 * (n : ℤ) := by exact_mod_cast hineq1
  have hhi : 3 * (n : ℤ) ≤ (3 * (a₀ : ℤ) + 2) * (θ' : ℤ) := by exact_mod_cast hineq2
  have ha_lo : -(M : ℤ) ≤ ab.1 := by omega
  have hb_lo : -(M : ℤ) ≤ ab.2 := by omega
  have hb_hi : ab.2 ≤ (M : ℤ) := by omega
  rw [quadOrderLe_iff]
  constructor
  · rintro ⟨_, hle_n⟩
    unfold quadPhi at hle_n
    by_cases hpos : 0 < ab.1
    · simp only [hpos, ↓reduceIte] at hle_n
      by_cases hle_a0 : ab.1 ≤ (a₀ : ℤ)
      · rcases eq_or_lt_of_le hle_a0 with heq | hlt
        · exact Or.inr (Or.inr (Or.inr ⟨heq, hb₀_max heq⟩))
        · exact Or.inr (Or.inl ⟨hpos, hlt⟩)
      · exfalso
        have hge : (a₀ : ℤ) + 1 ≤ ab.1 := by omega
        have hmul : ((a₀ : ℤ) + 1) * (θ' : ℤ) ≤ ab.1 * (θ' : ℤ) := by nlinarith
        nlinarith
    · simp only [hpos, ↓reduceIte] at hle_n
      exfalso
      have h1 : -(M : ℤ) * (θ' : ℤ) ≤ ab.1 * (θ' : ℤ) := by nlinarith
      have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
      have hn_lt : (n : ℤ) < (p : ℤ) / 3 := by nlinarith
      nlinarith
  · intro hord
    refine ⟨h1le.1, ?_⟩
    have hpos_le : 0 < ab.1 ∧ ab.1 ≤ (a₀ : ℤ) := by
      rcases hord with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    unfold quadPhi
    simp only [hpos_le.1, ↓reduceIte]
    have hmul : ab.1 * (θ' : ℤ) ≤ (a₀ : ℤ) * (θ' : ℤ) := by nlinarith
    nlinarith

/-- Sum of `p`-adic valuations of `f(k)` over `1 ≤ k ≤ n` equals the number of roots of `f`
with `1 ≤ φ(α) ≤ n` (counting multiplicity), under `(P1)`–`(P3)` (`main.tex:1008-1039`). -/
theorem sum_factorization_eq_count_quadPhi {β : ℤ} (hβ : ¬ IsSquare β) {f : ℤ[X]}
    {roots : List (ℤ × ℤ)}
    (hfac : f.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (roots.map fun ab ↦ X - C (quadToAlg β ab)).prod)
    (hno : ∀ ab ∈ roots, ¬ (ab.1 = 0 ∧ 0 < ab.2))
    {M n p θ' : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (hp : p.Prime)
    (hθ_lo : 3 * M < θ') (hθ_hi : 4 * M * θ' ≤ p) (hp_n : 3 * M * n < p)
    (hcoord : ∀ ab ∈ roots, ab.1.natAbs ≤ M ∧ ab.2.natAbs ≤ M ∧
      (quadToAlg β ab).trace.natAbs ≤ M ∧ (quadToAlg β ab).norm.natAbs ≤ M)
    (hP1 : ((θ' : ZMod p) ^ 2) =
      ((quadRingParam β).1 : ZMod p) + ((quadRingParam β).2 : ZMod p) * (θ' : ZMod p)) :
    ∑ k ∈ Finset.Icc 1 n, (f.eval (k : ℤ)).natAbs.factorization p =
      (roots.filter (fun ab ↦ decide (1 ≤ quadPhi p θ' ab ∧
        quadPhi p θ' ab ≤ (n : ℤ)))).length := by
  have : Fact p.Prime := ⟨hp⟩
  set A := QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2
  -- Define the ring homomorphism ψ : ℤ[θ] →+* ZMod p sending θ ↦ θ' (using P1).
  let ψ : A →+* ZMod p :=
    (QuadraticAlgebra.lift ⟨(θ' : ZMod p), by
      rw [← sq, hP1, zsmul_eq_mul, zsmul_eq_mul, mul_one]⟩).toRingHom
  have hψ_apply : ∀ ab : ℤ × ℤ, ψ (quadToAlg β ab) = ((quadPhi p θ' ab : ℤ) : ZMod p) := by
    intro ab
    have hψ_eval : ψ (quadToAlg β ab) = ab.2 • (1 : ZMod p) + ab.1 • (θ' : ZMod p) := by
      dsimp only [ψ, A]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, QuadraticAlgebra.lift_apply_apply,
        quadToAlg_re, quadToAlg_im]
    rw [hψ_eval, zsmul_eq_mul, zsmul_eq_mul, mul_one]
    unfold quadPhi
    by_cases hpos : 0 < ab.1
    · simp only [hpos, ↓reduceIte]; push_cast; ring
    · simp only [hpos, ↓reduceIte]; push_cast; simp; ring
  have hf_ne : ∀ k ∈ Finset.Icc 1 n, f.eval (k : ℤ) ≠ 0 := by
    intro k hk h0
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hmap : (f.map (algebraMap ℤ A)).eval (algebraMap ℤ A (k : ℤ)) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]
    rw [hfac, Polynomial.eval_list_prod] at hmap
    have : Fact (¬ IsSquare β) := ⟨hβ⟩
    have hK := congrArg (quadIntToRat β) hmap
    rw [map_zero, map_list_prod, List.prod_eq_zero_iff] at hK
    rcases List.mem_map.mp hK with ⟨y, hy, hy0⟩
    rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
    rcases List.mem_map.mp hq with ⟨ab, hab, rfl⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_sub] at hy0
    have heq := quadIntToRat_injective β (sub_eq_zero.mp hy0)
    have him := congrArg QuadraticAlgebra.im heq
    have hre := congrArg QuadraticAlgebra.re heq
    simp only [A, eq_intCast, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      quadToAlg_re, quadToAlg_im, Int.cast_id] at him hre
    exact hno ab hab ⟨him.symm, by omega⟩
  have hsq_eq := sq_eq_prod_quadMinPoly hβ hfac
  -- Compute 2 * ∑_{k=1}^n v_p(f(k)) = ∑_{ab ∈ roots} ∑_{k=1}^n v_p(q_ab(k)).
  have hdouble : 2 * ∑ k ∈ Finset.Icc 1 n, (f.eval (k : ℤ)).natAbs.factorization p =
      (roots.map fun ab ↦ ∑ k ∈ Finset.Icc 1 n,
        ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs.factorization p).sum := by
    have hper_k : ∀ k ∈ Finset.Icc 1 n,
        2 * (f.eval (k : ℤ)).natAbs.factorization p =
          (roots.map fun ab ↦
            ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs.factorization p).sum := by
      intro k hk
      have hfk0 : (f.eval (k : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hf_ne k hk)
      have hev_sq : (f.eval (k : ℤ)) ^ 2 =
          (roots.map fun ab ↦ (quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).prod := by
        have h := congrArg (Polynomial.eval (k : ℤ)) hsq_eq
        simpa [Polynomial.eval_pow, Polynomial.eval_list_prod, List.map_map,
          Function.comp_def] using h
      have hlist_natAbs : ∀ L : List (ℤ × ℤ),
          (L.map fun ab ↦ (quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).prod.natAbs =
            (L.map fun ab ↦ ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs).prod := by
        intro L
        induction L with
        | nil => simp
        | cons ab rest ih => simp [Int.natAbs_mul, ih]
      have habs_sq : (f.eval (k : ℤ)).natAbs ^ 2 =
          (roots.map fun ab ↦ ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs).prod := by
        have h := congrArg Int.natAbs hev_sq
        rw [Int.natAbs_pow, hlist_natAbs] at h
        exact h
      have hq_ne : ∀ ab ∈ roots,
          ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs ≠ 0 := by
        intro ab hab h0
        have hzero : (roots.map fun ab ↦
            ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs).prod = 0 :=
          List.prod_eq_zero (List.mem_map.mpr ⟨ab, hab, h0⟩)
        rw [hzero] at habs_sq
        exact pow_ne_zero 2 hfk0 habs_sq
      have hfac_lhs : ((f.eval (k : ℤ)).natAbs ^ 2).factorization p =
          2 * (f.eval (k : ℤ)).natAbs.factorization p := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      rw [← hfac_lhs, habs_sq]
      have hlist_fac : ∀ L : List (ℤ × ℤ),
          (∀ ab ∈ L, ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs ≠ 0) →
          (L.map fun ab ↦
              ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs).prod.factorization p =
            (L.map fun ab ↦
              ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs.factorization p).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons ab rest ih =>
          intro hL
          have h1 : ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs ≠ 0 :=
            hL ab List.mem_cons_self
          have h2 : (rest.map fun ab ↦
              ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs).prod ≠ 0 := by
            intro h0
            rcases List.mem_map.mp (List.prod_eq_zero_iff.mp h0) with ⟨ab', hab', h0'⟩
            exact hL ab' (List.mem_cons_of_mem _ hab') h0'
          simp only [List.map_cons, List.prod_cons, List.sum_cons]
          rw [Nat.factorization_mul h1 h2, Finsupp.add_apply,
            ih fun ab' hab' ↦ hL ab' (List.mem_cons_of_mem _ hab')]
      exact hlist_fac roots hq_ne
    rw [Finset.mul_sum, Finset.sum_congr rfl hper_k]
    have hswap : ∀ L : List (ℤ × ℤ),
        ∑ k ∈ Finset.Icc 1 n, (L.map fun ab ↦
            ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs.factorization p).sum =
          (L.map fun ab ↦ ∑ k ∈ Finset.Icc 1 n,
            ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs.factorization p).sum := by
      intro L
      induction L with
      | nil => simp
      | cons ab rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [Finset.sum_add_distrib, ih]
    exact hswap roots
  -- Evaluate the inner sum for each ab ∈ roots!
  have hphi_mod : ∀ ab ∈ roots, ∀ k ∈ Finset.Icc 1 n,
      ((k : ℤ) : ZMod p) = ψ (quadToAlg β ab) ↔ (k : ℤ) = quadPhi p θ' ab := by
    intro ab hab k hk
    rw [hψ_apply ab]
    have hbd := (quadPhi_order_embedding hM hθ_lo hθ_hi).1 ab (hcoord ab hab).1 (hcoord ab hab).2.1
      (hno ab hab)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hnp : n < p := by
      have : 1 * n ≤ 3 * M * n := by nlinarith
      omega
    constructor
    · intro hmod
      by_cases hab0 : ab = (0, 0)
      · subst hab0
        have hphi0 : quadPhi p θ' (0, 0) = (p : ℤ) := by simp [quadPhi]
        rw [hphi0] at hmod
        simp only [Int.cast_natCast, ZMod.natCast_self] at hmod
        have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp (by simpa using hmod)
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · have hlt_p : quadPhi p θ' ab < (p : ℤ) := hbd.2.2 hab0
        have hphi_nat : ((quadPhi p θ' ab).toNat : ℤ) = quadPhi p θ' ab :=
          Int.toNat_of_nonneg (by omega)
        rw [← hphi_nat, Int.cast_natCast, Int.cast_natCast] at hmod
        have hval := congrArg ZMod.val hmod
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval
        omega
    · intro heq; rw [heq]
  have hinner : ∀ ab ∈ roots,
      ∑ k ∈ Finset.Icc 1 n,
          ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs.factorization p =
        (if 1 ≤ quadPhi p θ' ab ∧ quadPhi p θ' ab ≤ (n : ℤ) then 1 else 0) +
        (if 1 ≤ quadPhi p θ' (quadConj β ab) ∧ quadPhi p θ' (quadConj β ab) ≤ (n : ℤ)
          then 1 else 0) := by
    intro ab hab
    have hconj_mem : quadConj β ab ∈ roots := by
      have hinv := roots_star_invariant hβ hfac
      have hm : quadConj β ab ∈ Multiset.ofList (roots.map (quadConj β)) :=
        Multiset.mem_coe.mpr (List.mem_map_of_mem hab)
      rw [hinv] at hm
      exact Multiset.mem_coe.mp hm
    by_cases ha0 : ab.1 = 0
    · -- Rational integer root: ab = (0, b) with b ≤ 0, so quadPhi = b + p > n and p ∤ (k - b).
      have hb0 : ab.2 ≤ 0 := by have := hno ab hab; omega
      have hconj_eq : quadConj β ab = ab := quadConj_of_fst_eq_zero ha0
      have hphi_gt : (n : ℤ) < quadPhi p θ' ab := by
        unfold quadPhi
        rw [ha0]
        simp only [lt_self_iff_false, ↓reduceIte, zero_mul, zero_add]
        have hhb : -(M : ℤ) ≤ ab.2 := by have := (hcoord ab hab).2.1; omega
        have h3Mn : 3 * (M : ℤ) * (n : ℤ) < (p : ℤ) := by exact_mod_cast hp_n
        have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
        have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
        nlinarith
      have hnot_in : ¬ (1 ≤ quadPhi p θ' ab ∧ quadPhi p θ' ab ≤ (n : ℤ)) := by omega
      simp only [hconj_eq, hnot_in, ↓reduceIte, add_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hq_sq : (quadMinPoly β (quadToAlg β ab)).eval (k : ℤ) = ((k : ℤ) - ab.2) ^ 2 := by
        rw [quadMinPoly_eval]
        simp only [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def, quadToAlg_re,
          quadToAlg_im, ha0]
        ring
      rw [hq_sq]
      refine Nat.factorization_eq_zero_of_not_dvd ?_
      rw [Int.natAbs_pow]
      intro hdvd
      have hd1 : p ∣ ((k : ℤ) - ab.2).natAbs := hp.dvd_of_dvd_pow hdvd
      have hpos : 0 < ((k : ℤ) - ab.2).natAbs := by omega
      have hle := Nat.le_of_dvd hpos hd1
      have hhb : ab.2.natAbs ≤ M := (hcoord ab hab).2.1
      have hbound : ((k : ℤ) - ab.2).natAbs ≤ n + M := by omega
      nlinarith
    · -- Non-rational quadratic root: ab.1 ≠ 0, so q_ab(k) ≠ 0 and |q_ab(k)| < p²!
      have hterm : ∀ k ∈ Finset.Icc 1 n,
          ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs.factorization p =
            (if (k : ℤ) = quadPhi p θ' ab then 1 else 0) +
            (if (k : ℤ) = quadPhi p θ' (quadConj β ab) then 1 else 0) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        have hq_ne : ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs ≠ 0 :=
          Int.natAbs_ne_zero.mpr (quadMinPoly_eval_ne_zero_of_im_ne_zero hβ
            (by simpa [quadToAlg_im] using ha0) (k : ℤ))
        have hq_lt : ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs < p ^ 2 := by
          rw [quadMinPoly_eval]
          have htr : (quadToAlg β ab).trace.natAbs ≤ M := (hcoord ab hab).2.2.1
          have hnm : (quadToAlg β ab).norm.natAbs ≤ M := (hcoord ab hab).2.2.2
          have habs_le : ((k : ℤ) ^ 2 - (quadToAlg β ab).trace * (k : ℤ) +
              (quadToAlg β ab).norm).natAbs ≤ n ^ 2 + M * n + M := by
            have h1 : (-(M : ℤ) * (n : ℤ)) ≤ (quadToAlg β ab).trace * (k : ℤ) ∧
                (quadToAlg β ab).trace * (k : ℤ) ≤ (M : ℤ) * (n : ℤ) := by
              have : -(M : ℤ) ≤ (quadToAlg β ab).trace ∧ (quadToAlg β ab).trace ≤ (M : ℤ) := by
                omega
              constructor <;> nlinarith
            have h2 : -(M : ℤ) ≤ (quadToAlg β ab).norm ∧ (quadToAlg β ab).norm ≤ (M : ℤ) := by
              omega
            have h3 : (k : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
            zify
            rw [abs_le]
            constructor <;> nlinarith
          have hn_le_Mn : n ≤ M * n := Nat.le_mul_of_pos_left n hM
          have hM_le_Mn : M ≤ M * n := Nat.le_mul_of_pos_right M hn
          have hnsq_le : n ^ 2 ≤ (M * n) ^ 2 := Nat.pow_le_pow_left hn_le_Mn 2
          have h1_le_Mn : 1 ≤ M * n := Nat.mul_pos hM hn
          have hlt2 : n ^ 2 + M * n + M < (3 * M * n) ^ 2 := by
            have h3sq : (3 * M * n) ^ 2 = 9 * (M * n) ^ 2 := by ring
            have hMn_le_sq : M * n ≤ (M * n) ^ 2 := Nat.le_self_pow (by decide) (M * n)
            omega
          have hsq : (3 * M * n) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hp_n (by decide)
          omega
        have hval_le1 : ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs.factorization p ≤
          1 := by
          by_contra hgt
          have h2 : 2 ≤ ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs.factorization p := by
            omega
          have hdvd2 : p ^ 2 ∣ ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs :=
            dvd_trans (Nat.pow_dvd_pow p h2) (Nat.ordProj_dvd _ p)
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hq_ne) hdvd2
          omega
        -- Check divisibility by p via ψ : A →+* ZMod p!
        have hdvd_iff : p ∣ ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs ↔
            (k : ℤ) = quadPhi p θ' ab ∨ (k : ℤ) = quadPhi p θ' (quadConj β ab) := by
          rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have hpsi_q : (((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ) : ℤ) : ZMod p) =
              ((k : ℤ) - ψ (quadToAlg β ab)) * ((k : ℤ) - ψ (quadToAlg β (quadConj β ab))) := by
            have h1 : (((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ) : ℤ) : ZMod p) =
                ψ (((quadMinPoly β (quadToAlg β ab)).map (algebraMap ℤ A)).eval
                  (algebraMap ℤ A (k : ℤ))) := by
              rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
              simp [ψ]
            rw [h1, quadMinPoly_map, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, map_mul, map_sub, map_sub,
              ← quadToAlg_quadConj]
            simp
          rw [hpsi_q, mul_eq_zero, sub_eq_zero, sub_eq_zero, hphi_mod ab hab k hk,
            hphi_mod (quadConj β ab) hconj_mem k hk]
        -- Also ab and quadConj β ab have opposite signs for .1, so they cannot BOTH equal k ≤ n!
        have hdisj : ¬ ((k : ℤ) = quadPhi p θ' ab ∧ (k : ℤ) = quadPhi p θ' (quadConj β ab)) := by
          rintro ⟨he1, he2⟩
          have hneg : ∀ x ∈ roots, x.1 < 0 → (n : ℤ) < quadPhi p θ' x := by
            intro x hx hxneg
            unfold quadPhi
            have hnx : ¬ (0 < x.1) := by omega
            simp only [hnx, ↓reduceIte]
            have hx1 : -(M : ℤ) ≤ x.1 := by have := (hcoord x hx).1; omega
            have hx2 : -(M : ℤ) ≤ x.2 := by have := (hcoord x hx).2.1; omega
            have h4p : 4 * (M : ℤ) * (θ' : ℤ) ≤ (p : ℤ) := by exact_mod_cast hθ_hi
            have h3Mn : 3 * (M : ℤ) * (n : ℤ) < (p : ℤ) := by exact_mod_cast hp_n
            have h3M : 3 * (M : ℤ) < (θ' : ℤ) := by exact_mod_cast hθ_lo
            have h1 : -(M : ℤ) * (θ' : ℤ) ≤ x.1 * (θ' : ℤ) := by nlinarith
            have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
            nlinarith
          by_cases hpos : 0 < ab.1
          · have hlt := hneg (quadConj β ab) hconj_mem (by rw [quadConj_fst]; omega)
            omega
          · have hlt := hneg ab hab (by omega)
            omega
        by_cases hdvd : p ∣ ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs
        · have hval1 : ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs.factorization p =
          1 := by
            have hpos := hp.factorization_pos_of_dvd hq_ne hdvd
            omega
          rw [hval1]
          rcases hdvd_iff.mp hdvd with h1 | h2
          · have h2' : (k : ℤ) ≠ quadPhi p θ' (quadConj β ab) := fun h2 ↦ hdisj ⟨h1, h2⟩
            rw [show (if (k : ℤ) = quadPhi p θ' ab then (1 : ℕ) else 0) = 1 from by simp [h1],
              show (if (k : ℤ) = quadPhi p θ' (quadConj β ab) then (1 : ℕ) else 0) = 0 from by
                simp [h2']]
          · have h1' : (k : ℤ) ≠ quadPhi p θ' ab := fun h1 ↦ hdisj ⟨h1, h2⟩
            rw [show (if (k : ℤ) = quadPhi p θ' ab then (1 : ℕ) else 0) = 0 from by simp [h1'],
              show (if (k : ℤ) = quadPhi p θ' (quadConj β ab) then (1 : ℕ) else 0) = 1 from by
                simp [h2]]
        · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
          have hnot : ¬ ((k : ℤ) = quadPhi p θ' ab ∨ (k : ℤ) = quadPhi p θ' (quadConj β ab)) :=
            mt hdvd_iff.mpr hdvd
          push Not at hnot
          simp [hnot.1, hnot.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hind : ∀ z : ℤ,
          ∑ k ∈ Finset.Icc 1 n, (if (k : ℤ) = z then 1 else 0) =
            if 1 ≤ z ∧ z ≤ (n : ℤ) then 1 else 0 := by
        intro z
        by_cases hz : 1 ≤ z ∧ z ≤ (n : ℤ)
        · simp only [hz.1, hz.2, and_self, ↓reduceIte]
          rw [Finset.sum_eq_single z.toNat]
          · have hzeq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
            exact ite_eq_left_iff.mpr fun h ↦ absurd hzeq h
          · intro k _ hne
            have hne' : (k : ℤ) ≠ z := by omega
            simp only [hne', ↓reduceIte]
          · intro hmem
            exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
        · simp only [hz, ↓reduceIte]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk' := Finset.mem_Icc.mp hk
          have hne' : (k : ℤ) ≠ z := by omega
          simp only [hne', ↓reduceIte]
      rw [hind, hind]
  -- Sum hinner over roots and use star-invariance!
  have hsum_eq : (roots.map fun ab ↦ ∑ k ∈ Finset.Icc 1 n,
        ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs.factorization p).sum =
      2 * (roots.filter (fun ab ↦
        decide (1 ≤ quadPhi p θ' ab ∧ quadPhi p θ' ab ≤ (n : ℤ)))).length := by
    have hmap_eq : (roots.map fun ab ↦ ∑ k ∈ Finset.Icc 1 n,
          ((quadMinPoly β (quadToAlg β ab)).eval (k : ℤ)).natAbs.factorization p) =
        roots.map (fun ab ↦
          (if 1 ≤ quadPhi p θ' ab ∧ quadPhi p θ' ab ≤ (n : ℤ) then 1 else 0) +
          (if 1 ≤ quadPhi p θ' (quadConj β ab) ∧ quadPhi p θ' (quadConj β ab) ≤ (n : ℤ)
            then 1 else 0)) :=
      List.map_congr_left hinner
    rw [hmap_eq]
    set P : ℤ × ℤ → Prop := fun ab ↦ 1 ≤ quadPhi p θ' ab ∧ quadPhi p θ' ab ≤ (n : ℤ)
    have hsum_add : ∀ L : List (ℤ × ℤ),
        (L.map fun ab ↦ (if P ab then 1 else 0) + (if P (quadConj β ab) then 1 else 0)).sum =
          (L.map fun ab ↦ if P ab then 1 else 0).sum +
          ((L.map (quadConj β)).map fun ab ↦ if P ab then 1 else 0).sum := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    rw [hsum_add]
    have hconj_sum : ((roots.map (quadConj β)).map fun ab ↦ if P ab then 1 else 0).sum =
        (roots.map fun ab ↦ if P ab then 1 else 0).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, roots_star_invariant hβ hfac,
        Multiset.map_coe, Multiset.sum_coe]
    rw [hconj_sum]
    have hcount_eq : ∀ L : List (ℤ × ℤ),
        (L.map fun ab ↦ if P ab then 1 else 0).sum =
          (L.filter (fun ab ↦ decide (P ab))).length := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ih =>
        by_cases hx : P x <;> simp [hx, ih]; omega
    rw [hcount_eq]
    dsimp only [P]
    omega
  omega

/-- **Unbalanced valuation theorem (`main.tex:1008-1040`, Appendix B)**: under `(P1)`–`(P3)`,
`v_p(monicSeq f n) ≠ v_p(monicSeq g n)`. -/
theorem unbalanced_valuation_ne_zero {β : ℤ} (hβ : ¬ IsSquare β) {f g : ℤ[X]}
    {rootsF rootsG : List (ℤ × ℤ)}
    (hf : f.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (rootsF.map fun ab ↦ X - C (quadToAlg β ab)).prod)
    (hg : g.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (rootsG.map fun ab ↦ X - C (quadToAlg β ab)).prod)
    (hnoF : ∀ ab ∈ rootsF, ¬ (ab.1 = 0 ∧ 0 < ab.2))
    (hnoG : ∀ ab ∈ rootsG, ¬ (ab.1 = 0 ∧ 0 < ab.2))
    {M a₀ n p θ' : ℕ} {b₀ : ℤ} (hM : 1 ≤ M) (ha₀ : 1 ≤ a₀) (hn : 1 ≤ n) (hp : p.Prime)
    (hθ_lo : 3 * M < θ') (hθ_hi : 4 * M * θ' ≤ p) (hp_n : 3 * M * n < p)
    (hineq1 : (3 * a₀ + 1) * θ' ≤ 3 * n) (hineq2 : 3 * n ≤ (3 * a₀ + 2) * θ')
    (hcoordF : ∀ ab ∈ rootsF, ab.1.natAbs ≤ M ∧ ab.2.natAbs ≤ M ∧
      (quadToAlg β ab).trace.natAbs ≤ M ∧ (quadToAlg β ab).norm.natAbs ≤ M)
    (hcoordG : ∀ ab ∈ rootsG, ab.1.natAbs ≤ M ∧ ab.2.natAbs ≤ M ∧
      (quadToAlg β ab).trace.natAbs ≤ M ∧ (quadToAlg β ab).norm.natAbs ≤ M)
    (hb₀F : ∀ ab ∈ rootsF, ab.1 = (a₀ : ℤ) → ab.2 ≤ b₀)
    (hb₀G : ∀ ab ∈ rootsG, ab.1 = (a₀ : ℤ) → ab.2 ≤ b₀)
    (hunbal : (rootsF.filter (fun ab ↦ quadOrderLe ab ((a₀ : ℤ), b₀))).length ≠
      (rootsG.filter (fun ab ↦ quadOrderLe ab ((a₀ : ℤ), b₀))).length)
    (hP1 : ((θ' : ZMod p) ^ 2) =
      ((quadRingParam β).1 : ZMod p) + ((quadRingParam β).2 : ZMod p) * (θ' : ZMod p)) :
    (monicSeq f n).natAbs.factorization p ≠ (monicSeq g n).natAbs.factorization p := by
  have hf_val : ∑ k ∈ Finset.Icc 1 n, (f.eval (k : ℤ)).natAbs.factorization p =
      (rootsF.filter (fun ab ↦ quadOrderLe ab ((a₀ : ℤ), b₀))).length := by
    rw [sum_factorization_eq_count_quadPhi hβ hf hnoF hM hn hp hθ_lo hθ_hi hp_n hcoordF hP1]
    congr 1
    refine List.filter_congr fun ab hab ↦ ?_
    exact Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq]
      exact quadPhi_le_n_iff hM ha₀ hθ_lo hθ_hi hp_n hineq1 hineq2 (hcoordF ab hab).1
        (hcoordF ab hab).2.1 (hnoF ab hab) (hb₀F ab hab))
  have hg_val : ∑ k ∈ Finset.Icc 1 n, (g.eval (k : ℤ)).natAbs.factorization p =
      (rootsG.filter (fun ab ↦ quadOrderLe ab ((a₀ : ℤ), b₀))).length := by
    rw [sum_factorization_eq_count_quadPhi hβ hg hnoG hM hn hp hθ_lo hθ_hi hp_n hcoordG hP1]
    congr 1
    refine List.filter_congr fun ab hab ↦ ?_
    exact Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq]
      exact quadPhi_le_n_iff hM ha₀ hθ_lo hθ_hi hp_n hineq1 hineq2 (hcoordG ab hab).1
        (hcoordG ab hab).2.1 (hnoG ab hab) (hb₀G ab hab))
  have hprod_fac : ∀ (h : ℤ[X]) (roots : List (ℤ × ℤ)),
      h.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
        (roots.map fun ab ↦ X - C (quadToAlg β ab)).prod →
      (∀ ab ∈ roots, ¬ (ab.1 = 0 ∧ 0 < ab.2)) →
      (monicSeq h n).natAbs.factorization p =
        ∑ k ∈ Finset.Icc 1 n, (h.eval (k : ℤ)).natAbs.factorization p := by
    intro h roots hfac hno
    rw [monicSeq_eq_prod]
    have hne : ∀ k ∈ Finset.Icc 1 n, (h.eval (k : ℤ)).natAbs ≠ 0 := by
      intro k hk h0
      have h0z : h.eval (k : ℤ) = 0 := Int.natAbs_eq_zero.mp h0
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      set A := QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2
      have hmap : (h.map (algebraMap ℤ A)).eval (algebraMap ℤ A (k : ℤ)) = 0 := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, h0z, map_zero]
      rw [hfac, Polynomial.eval_list_prod] at hmap
      have : Fact (¬ IsSquare β) := ⟨hβ⟩
      have hK := congrArg (quadIntToRat β) hmap
      rw [map_zero, map_list_prod, List.prod_eq_zero_iff] at hK
      rcases List.mem_map.mp hK with ⟨y, hy, hy0⟩
      rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
      rcases List.mem_map.mp hq with ⟨ab, hab, rfl⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_sub] at hy0
      have heq := quadIntToRat_injective β (sub_eq_zero.mp hy0)
      have him := congrArg QuadraticAlgebra.im heq
      have hre := congrArg QuadraticAlgebra.re heq
      simp only [A, eq_intCast, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        quadToAlg_re, quadToAlg_im, Int.cast_id] at him hre
      exact hno ab hab ⟨him.symm, by omega⟩
    have habs : (∏ k ∈ Finset.Icc 1 n, h.eval (k : ℤ)).natAbs =
        ∏ k ∈ Finset.Icc 1 n, (h.eval (k : ℤ)).natAbs := by
      induction Finset.Icc 1 n using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, Int.natAbs_mul, ih]
    rw [habs, Nat.factorization_prod hne]
    induction Finset.Icc 1 n using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]
  rw [hprod_fac f rootsF hf hnoF, hprod_fac g rootsG hg hnoG, hf_val, hg_val]
  exact hunbal

end Papers.arxiv_2303_09204
