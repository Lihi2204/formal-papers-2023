module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Zaïmi, "On Salem numbers which are
   exceptional units", arXiv:2309.07723, https://arxiv.org/abs/2309.07723. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AlgebraicIntegers.SalemTrace
public import Papers.arxiv_2309_07723.CyclotomicTrace

import PaperLib.Algebra.Polynomial.JoukowskyLift
import TauCeti.Algebra.Polynomial.Card.BoundedCoeff

/-!
# Trace-Polynomial Construction of Salem Numbers Whose Powers Minus One Are Units

This module formalizes the parametric trace-polynomial construction of Salem numbers `α` of
prescribed degree `2 * t` for which `α ^ n - 1` is an algebraic unit, following Toufik Zaïmi's
preprint *On Salem numbers which are exceptional units* (`arXiv:2309.07723v1`,
`main.tex`, lines 222–237 and 737–842).

## Main declarations

* `Polynomial.traceConstructionOdd`, `Polynomial.traceConstructionOdd_def`:
  the polynomial `cyclotomicTracePoly n * (X - 2) * D * (X - C a) - 1 : ℤ[X]`.
* `Polynomial.traceConstructionEven`, `Polynomial.traceConstructionEven_def`:
  the polynomial `cyclotomicTracePoly n * (X ^ 2 - 4) * D * (X - C a) - 1 : ℤ[X]`.
* `Real.salem_trace_construction_odd`, `Real.salem_trace_construction_even`:
  existence of an integer threshold `B` above which `traceConstructionOdd n D a` and
  `traceConstructionEven n D a` are Salem trace polynomials of degree `t` whose corresponding
  Salem numbers `α` satisfy `IsAlgebraicUnit (α ^ n - 1)`.
* `Real.infinite_salem_of_traceConstruction_odd`, `Real.infinite_salem_of_traceConstruction_even`:
  infinitude of the resulting sets of Salem numbers `α` with `(minpoly ℤ α).natDegree = 2 * t` and
  `IsAlgebraicUnit (α ^ n - 1)`.
* `Real.salem_trace_construction_odd_nonvacuous_witness`,
  `Real.salem_trace_construction_even_nonvacuous_witness`: joint non-vacuity checks at
  `(n = 1, t = 2, D = 1)` and `(n = 2, t = 3, D = 1)`.

## Source correspondence

* `main.tex`:
  * Lines 222–237, 737–842: `Polynomial.traceConstructionOdd`,
    `Polynomial.traceConstructionEven`, `Real.salem_trace_construction_odd`,
    `Real.salem_trace_construction_even`, `Real.infinite_salem_of_traceConstruction_odd`,
    `Real.infinite_salem_of_traceConstruction_even`.
-/

@[expose] public section

namespace Papers.arxiv_2309_07723

open _root_.Polynomial _root_.Real

namespace Polynomial

section TraceConstructionDefs

/-- The trace-polynomial construction for odd exponents `n`:
`cyclotomicTracePoly n * (X - 2) * D * (X - C a) - 1`. -/
noncomputable def traceConstructionOdd (n : ℕ) (D : ℤ[X]) (a : ℤ) : ℤ[X] :=
  cyclotomicTracePoly n * (X - 2) * D * (X - C a) - 1

/-- Definitional expansion of `Polynomial.traceConstructionOdd`. -/
theorem traceConstructionOdd_def (n : ℕ) (D : ℤ[X]) (a : ℤ) :
    traceConstructionOdd n D a = cyclotomicTracePoly n * (X - 2) * D * (X - C a) - 1 := rfl

/-- The trace-polynomial construction for even exponents `n`:
`cyclotomicTracePoly n * (X ^ 2 - 4) * D * (X - C a) - 1`. -/
noncomputable def traceConstructionEven (n : ℕ) (D : ℤ[X]) (a : ℤ) : ℤ[X] :=
  cyclotomicTracePoly n * (X ^ 2 - 4) * D * (X - C a) - 1

/-- Definitional expansion of `Polynomial.traceConstructionEven`. -/
theorem traceConstructionEven_def (n : ℕ) (D : ℤ[X]) (a : ℤ) :
    traceConstructionEven n D a = cyclotomicTracePoly n * (X ^ 2 - 4) * D * (X - C a) - 1 := rfl

end TraceConstructionDefs

end Polynomial

open Polynomial

namespace Real

section PrivateHelpers

private lemma aeval_real_eq_eval_map (p : ℤ[X]) (x : ℝ) :
    aeval x p = (p.map (Int.castRingHom ℝ)).eval x := by
  rw [aeval_def, eval_map, RingHom.ext_int (algebraMap ℤ ℝ) (Int.castRingHom ℝ)]

private lemma aeval_complex_eq_eval_map (p : ℤ[X]) (z : ℂ) :
    aeval z p = (p.map (Int.castRingHom ℂ)).eval z := by
  rw [aeval_def, eval_map, RingHom.ext_int (algebraMap ℤ ℂ) (Int.castRingHom ℂ)]

private lemma aeval_complex_ofReal (p : ℤ[X]) (x : ℝ) :
    aeval (x : ℂ) p = ((aeval x p : ℝ) : ℂ) := by
  rw [aeval_def, aeval_def]
  have h : algebraMap ℤ ℂ = Complex.ofRealHom.comp (algebraMap ℤ ℝ) := RingHom.ext_int _ _
  rw [h]
  exact (hom_eval₂ p (algebraMap ℤ ℝ) Complex.ofRealHom x).symm

private lemma map_real_rat_comp (p : ℤ[X]) :
    (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) = p.map (Int.castRingHom ℝ) := by
  rw [Polynomial.map_map]
  congr 1

private lemma map_complex_real_comp (p : ℤ[X]) :
    (p.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) = p.map (Int.castRingHom ℂ) := by
  rw [Polynomial.map_map]
  congr 1

private lemma monic_mul_X_sub_C_sub_one {F : ℤ[X]} (hF : F.Monic) (a : ℤ) :
    (F * (X - C a) - 1).Monic := by
  have hP : (F * (X - C a)).Monic := hF.mul (monic_X_sub_C a)
  have hdeg : (1 : ℤ[X]).degree < (F * (X - C a)).degree := by
    rw [degree_one, degree_eq_natDegree hP.ne_zero, hF.natDegree_mul (monic_X_sub_C a),
      natDegree_X_sub_C]
    exact_mod_cast Nat.zero_lt_succ F.natDegree
  exact hP.sub_of_left hdeg

private lemma natDegree_mul_X_sub_C_sub_one {F : ℤ[X]} (hF : F.Monic) (hF1 : 1 ≤ F.natDegree)
    (a : ℤ) : (F * (X - C a) - 1).natDegree = F.natDegree + 1 := by
  have hP : (F * (X - C a)).natDegree = F.natDegree + 1 := by
    rw [hF.natDegree_mul (monic_X_sub_C a), natDegree_X_sub_C]
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one, hP]; omega), hP]

private lemma eval_neg_of_sep_index {d : ℕ} {Fr : ℝ[X]} {r : Fin d → ℝ}
    (hprod : ∀ x : ℝ, Fr.eval x = ∏ i : Fin d, (x - r i)) {j : ℕ} (hj : j ≤ d)
    (hodd : Odd (d - j)) {x : ℝ} (hlt : ∀ i : Fin d, i.val < j → r i < x)
    (hge : ∀ i : Fin d, j ≤ i.val → x < r i) : Fr.eval x < 0 := by
  classical
  rw [hprod]
  have hfac : ∀ i : Fin d,
      x - r i = (if j ≤ i.val then (-1 : ℝ) else 1) *
        (if j ≤ i.val then r i - x else x - r i) := fun i ↦ by
    split_ifs <;> ring
  have hprod_split :
      ∏ i : Fin d, (x - r i) =
        (∏ i : Fin d, if j ≤ i.val then (-1 : ℝ) else 1) *
          ∏ i : Fin d, (if j ≤ i.val then r i - x else x - r i) := by
    calc ∏ i : Fin d, (x - r i)
        = ∏ i : Fin d, ((if j ≤ i.val then (-1 : ℝ) else 1) *
            (if j ≤ i.val then r i - x else x - r i)) :=
          Finset.prod_congr rfl fun i _ ↦ hfac i
      _ = (∏ i : Fin d, if j ≤ i.val then (-1 : ℝ) else 1) *
            ∏ i : Fin d, (if j ≤ i.val then r i - x else x - r i) :=
          Finset.prod_mul_distrib
  rw [hprod_split]
  have hpos : 0 < ∏ i : Fin d, (if j ≤ i.val then r i - x else x - r i) := by
    refine Finset.prod_pos fun i _ ↦ ?_
    split_ifs with hi
    · exact sub_pos.mpr (hge i hi)
    · exact sub_pos.mpr (hlt i (Nat.lt_of_not_le hi))
  have hcard : (Finset.univ.filter fun i : Fin d ↦ j ≤ i.val).card = d - j := by
    let e : {i : Fin d // j ≤ i.val} ≃ Fin (d - j) :=
      { toFun := fun i ↦ ⟨i.1.val - j, by omega⟩
        invFun := fun k ↦ ⟨⟨j + k.val, by omega⟩, by simp⟩
        left_inv := fun i ↦ Subtype.ext (Fin.ext (by dsimp; omega))
        right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
    rw [← Fintype.card_subtype, Fintype.card_of_bijective e.bijective, Fintype.card_fin]
  have hsign : (∏ i : Fin d, if j ≤ i.val then (-1 : ℝ) else 1) = (-1 : ℝ) ^ (d - j) := by
    rw [← Finset.prod_filter (p := fun i : Fin d ↦ j ≤ i.val) (f := fun _ ↦ (-1 : ℝ)),
      Finset.prod_const, hcard]
  rw [hsign, hodd.neg_one_pow]
  linarith

private lemma exists_root_Ioo_of_neg_pos {Rr : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hu : Rr.eval u < 0) (hv : 0 < Rr.eval v) :
    ∃ η ∈ Set.Ioo u v, Rr.eval η = 0 := by
  obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Icc huv.le Rr.continuous.continuousOn
    ⟨hu.le, hv.le⟩
  refine ⟨η, ⟨lt_of_le_of_ne hη_mem.1 fun h ↦ ?_, lt_of_le_of_ne hη_mem.2 fun h ↦ ?_⟩, hη_eq⟩
  · subst h; dsimp at hη_eq; linarith
  · subst h; dsimp at hη_eq; linarith

private lemma exists_root_Ioo_of_pos_neg {Rr : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hu : 0 < Rr.eval u) (hv : Rr.eval v < 0) :
    ∃ η ∈ Set.Ioo u v, Rr.eval η = 0 := by
  obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Icc' huv.le Rr.continuous.continuousOn
    ⟨hv.le, hu.le⟩
  refine ⟨η, ⟨lt_of_le_of_ne hη_mem.1 fun h ↦ ?_, lt_of_le_of_ne hη_mem.2 fun h ↦ ?_⟩, hη_eq⟩
  · subst h; dsimp at hη_eq; linarith
  · subst h; dsimp at hη_eq; linarith

private lemma pair_roots_between {d : ℕ} {Fr : ℝ[X]} {r : Fin d → ℝ} (hr : StrictMono r)
    (hprod : ∀ x : ℝ, Fr.eval x = ∏ i : Fin d, (x - r i)) (hroot : ∀ i, Fr.eval (r i) = 0)
    (hle2 : ∀ i, r i ≤ 2) {i0 i1 : Fin d} (hi : i0.val + 1 = i1.val) (hodd : Odd (d - i1.val))
    {a : ℝ} (ha_gt : 2 + |Fr.eval ((r i0 + r i1) / 2)|⁻¹ < a) :
    ∃ η₁ η₂ : ℝ, r i0 < η₁ ∧ η₁ < η₂ ∧ η₂ < r i1 ∧
      (Fr * (X - C a) - 1).eval η₁ = 0 ∧ (Fr * (X - C a) - 1).eval η₂ = 0 := by
  set γ : ℝ := (r i0 + r i1) / 2
  have hi01 : i0 < i1 := Fin.lt_def.mpr (by omega)
  have hri : r i0 < r i1 := hr hi01
  have hγ_gt : r i0 < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < r i1 := by dsimp [γ]; linarith
  have hFr_neg : Fr.eval γ < 0 := by
    refine eval_neg_of_sep_index hprod i1.isLt.le hodd (fun i hij ↦ ?_) (fun i hij ↦ ?_)
    · exact (hr.monotone (Fin.le_def.mpr (by omega : i.val ≤ i0.val))).trans_lt hγ_gt
    · exact hγ_lt.trans_le (hr.monotone (Fin.le_def.mpr hij))
  have hFr_abs : |Fr.eval γ| = -Fr.eval γ := abs_of_neg hFr_neg
  have hFr_pos_abs : 0 < |Fr.eval γ| := abs_pos.mpr hFr_neg.ne
  have hγ_lt2 : γ < 2 := hγ_lt.trans_le (hle2 i1)
  have ha_sub : |Fr.eval γ|⁻¹ < a - γ := by linarith
  have hmul_gt : 1 < Fr.eval γ * (γ - a) := by
    have hmul : 1 < (-Fr.eval γ) * (a - γ) := by
      calc (1 : ℝ) = |Fr.eval γ| * |Fr.eval γ|⁻¹ := (mul_inv_cancel₀ hFr_pos_abs.ne').symm
        _ < |Fr.eval γ| * (a - γ) := mul_lt_mul_of_pos_left ha_sub hFr_pos_abs
        _ = (-Fr.eval γ) * (a - γ) := by rw [hFr_abs]
    linarith
  set Rr : ℝ[X] := Fr * (X - C a) - 1
  have hRr_i0 : Rr.eval (r i0) < 0 := by
    simp only [Rr, eval_sub, eval_mul, eval_X, eval_C, eval_one, hroot i0, zero_mul, zero_sub]
    norm_num
  have hRr_i1 : Rr.eval (r i1) < 0 := by
    simp only [Rr, eval_sub, eval_mul, eval_X, eval_C, eval_one, hroot i1, zero_mul, zero_sub]
    norm_num
  have hRr_γ : 0 < Rr.eval γ := by
    simp only [Rr, eval_sub, eval_mul, eval_X, eval_C, eval_one]
    linarith
  obtain ⟨η₁, hη₁_mem, hη₁_eq⟩ := exists_root_Ioo_of_neg_pos hγ_gt hRr_i0 hRr_γ
  obtain ⟨η₂, hη₂_mem, hη₂_eq⟩ := exists_root_Ioo_of_pos_neg hγ_lt hRr_γ hRr_i1
  exact ⟨η₁, η₂, hη₁_mem.1, hη₁_mem.2.trans hη₂_mem.1, hη₂_mem.2, hη₁_eq, hη₂_eq⟩

private lemma finset_card_two_mul_of_pairs {d offset m : ℕ} (hdm : offset + 2 * m = d)
    {Rr : ℝ[X]} {r : Fin d → ℝ} (hr : StrictMono r) (hle2 : ∀ i, r i ≤ 2)
    (hm2 : ∀ i, -2 ≤ r i) {η₁ η₂ : Fin m → ℝ}
    (hspec : ∀ k : Fin m,
      r ⟨offset + 2 * k.val, by omega⟩ < η₁ k ∧ η₁ k < η₂ k ∧
        η₂ k < r ⟨offset + 2 * k.val + 1, by omega⟩ ∧
        Rr.eval (η₁ k) = 0 ∧ Rr.eval (η₂ k) = 0) :
    let g : Fin m × Bool → ℝ := fun p ↦ if p.2 then η₂ p.1 else η₁ p.1
    (Finset.univ.image g).card = 2 * m ∧
      ∀ x ∈ Finset.univ.image g,
        Rr.eval x = 0 ∧ -2 < x ∧ x < 2 ∧ (∀ h0 : 0 < d, offset = 1 → r ⟨0, h0⟩ < x) := by
  classical
  intro g
  have hg_inj : Function.Injective g := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ heq
    have hlt_iff : ∀ a b : Fin m, a < b →
        g (a, false) < g (b, false) ∧ g (a, true) < g (b, false) ∧
        g (a, false) < g (b, true) ∧ g (a, true) < g (b, true) := fun a b hab ↦ by
      have hab_val : a.val < b.val := Fin.lt_def.mp hab
      have hbi : b.val < m := b.isLt
      have hai : a.val < m := a.isLt
      have hmid : r ⟨offset + 2 * a.val + 1, by omega⟩ ≤ r ⟨offset + 2 * b.val, by omega⟩ :=
        hr.monotone (Fin.le_def.mpr (by dsimp; omega))
      have ha := hspec a
      have hb := hspec b
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [g] <;> linarith
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have h4 := hlt_iff k₁ k₂ hlt
      cases b₁ <;> cases b₂ <;> simp only [Prod.mk.injEq] at * <;> linarith
    · cases b₁ <;> cases b₂
      · rfl
      · exact absurd (by simpa [g] using heq) (hspec k₁).2.1.ne
      · exact absurd (by simpa [g] using heq) (hspec k₁).2.1.ne'
      · rfl
    · have h4 := hlt_iff k₂ k₁ hgt
      cases b₁ <;> cases b₂ <;> simp only [Prod.mk.injEq] at * <;> linarith
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, mul_comm]
  · intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨⟨k, b⟩, _, rfl⟩
    have hk := hspec k
    have hlo : -2 ≤ r ⟨offset + 2 * k.val, by omega⟩ := hm2 _
    have hhi : r ⟨offset + 2 * k.val + 1, by omega⟩ ≤ 2 := hle2 _
    cases b <;> dsimp [g]
    · refine ⟨hk.2.2.2.1, by linarith, by linarith, fun h0 h1 ↦ ?_⟩
      exact (hr (Fin.lt_def.mpr (by omega : 0 < offset + 2 * k.val))).trans hk.1
    · refine ⟨hk.2.2.2.2, by linarith, by linarith, fun h0 h1 ↦ ?_⟩
      exact (hr (Fin.lt_def.mpr (by omega : 0 < offset + 2 * k.val))).trans (hk.1.trans hk.2.1)

private lemma finish_real_roots {F : ℤ[X]} (hF_mon : F.Monic) (hF_deg : 1 ≤ F.natDegree)
    {a : ℤ} (ha3 : 3 ≤ a) {s_in : Finset ℝ} (hs_in_card : s_in.card = F.natDegree)
    (hs_in_roots : ∀ x ∈ s_in, (F.map (Int.castRingHom ℝ) * (X - C (a : ℝ)) - 1).eval x = 0)
    (hs_in_lt2 : ∀ x ∈ s_in, x ∈ Set.Ioo (-2 : ℝ) 2) {η_top : ℝ}
    (hη_top_mem : η_top ∈ Set.Ioo (a : ℝ) (a + 1))
    (hη_top_eq : (F.map (Int.castRingHom ℝ) * (X - C (a : ℝ)) - 1).eval η_top = 0) :
    (F * (X - C a) - 1).Monic ∧
      (F * (X - C a) - 1).natDegree = F.natDegree + 1 ∧
      ((F * (X - C a) - 1).map (Int.castRingHom ℝ)).Splits ∧
      ((F * (X - C a) - 1).map (Int.castRingHom ℝ)).Separable ∧
      ∃ η ∈ Set.Ioo (a : ℝ) (a + 1), aeval η (F * (X - C a) - 1) = 0 ∧
        ∀ w : ℝ, w ≠ η → aeval w (F * (X - C a) - 1) = 0 → w ∈ Set.Ioo (-2 : ℝ) 2 := by
  have ha_real3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
  have hη_top_not : η_top ∉ s_in := fun hmem ↦ by
    have hlt := (hs_in_lt2 η_top hmem).2
    linarith [hη_top_mem.1]
  set R : ℤ[X] := F * (X - C a) - 1
  set Rr : ℝ[X] := R.map (Int.castRingHom ℝ)
  have hRr_eq : Rr = F.map (Int.castRingHom ℝ) * (X - C (a : ℝ)) - 1 := by simp [Rr, R]
  set s : Finset ℝ := insert η_top s_in
  have hR_mon : R.Monic := monic_mul_X_sub_C_sub_one hF_mon a
  have hR_deg : R.natDegree = F.natDegree + 1 := natDegree_mul_X_sub_C_sub_one hF_mon hF_deg a
  have hRr_ne : Rr ≠ 0 := (hR_mon.map _).ne_zero
  have hs_roots : ∀ x ∈ s, Rr.IsRoot x := fun x hx ↦ by
    rw [IsRoot.def, hRr_eq]
    rcases Finset.mem_insert.mp hx with rfl | hx_in
    · exact hη_top_eq
    · exact hs_in_roots x hx_in
  have hs_card_eq : s.card = Rr.natDegree := by
    rw [Finset.card_insert_of_notMem hη_top_not, hs_in_card,
      show Rr.natDegree = R.natDegree from hR_mon.natDegree_map (Int.castRingHom ℝ), hR_deg]
  obtain ⟨hsp, hsep, hcomplex⟩ :=
    splits_real_and_separable_of_card_roots hRr_ne hs_roots hs_card_eq
  have hη_top_aeval : aeval η_top R = 0 := by
    rw [aeval_real_eq_eval_map R η_top, show R.map (Int.castRingHom ℝ) = Rr from rfl, hRr_eq]
    exact hη_top_eq
  refine ⟨hR_mon, hR_deg, hsp, hsep, η_top, hη_top_mem, hη_top_aeval, fun w hne hw ↦ ?_⟩
  have hwc : aeval (w : ℂ) Rr = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_complex_real_comp, ← aeval_complex_eq_eval_map,
      aeval_complex_ofReal, hw, Complex.ofReal_zero]
  obtain ⟨x, hx_s, hwx⟩ := hcomplex (w : ℂ) hwc
  obtain rfl : x = w := Complex.ofReal_injective hwx
  rcases Finset.mem_insert.mp hx_s with rfl | hx_in
  · exact (hne rfl).elim
  · exact hs_in_lt2 x hx_in

private lemma exists_pair_roots_finset_of_offset {d offset m : ℕ} (hdm : offset + 2 * m = d)
    {Fr : ℝ[X]} {r : Fin d → ℝ} (hr : StrictMono r)
    (hprod : ∀ x : ℝ, Fr.eval x = ∏ i : Fin d, (x - r i)) (hroot : ∀ i, Fr.eval (r i) = 0)
    (hm2 : ∀ i, -2 ≤ r i) (hle2 : ∀ i, r i ≤ 2)
    (hodd_k : ∀ k : Fin m, Odd (d - (offset + 2 * k.val + 1))) :
    ∃ A_pair : ℤ, 3 ≤ A_pair ∧ ∀ a : ℤ, A_pair < a → ∃ s_pair : Finset ℝ,
      s_pair.card = 2 * m ∧
      ∀ x ∈ s_pair, (Fr * (X - C (a : ℝ)) - 1).eval x = 0 ∧
        -2 < x ∧ x < 2 ∧ (∀ h0 : 0 < d, offset = 1 → r ⟨0, h0⟩ < x) := by
  classical
  let γ : Fin m → ℝ := fun k ↦
    (r ⟨offset + 2 * k.val, by omega⟩ + r ⟨offset + 2 * k.val + 1, by omega⟩) / 2
  let A_sum : ℝ := ∑ k : Fin m, (2 + |Fr.eval (γ k)|⁻¹)
  refine ⟨max 3 ⌈A_sum⌉, le_max_left _ _, fun a ha ↦ ?_⟩
  have ha_ceil : (⌈A_sum⌉ : ℝ) < (a : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (le_max_right 3 ⌈A_sum⌉) ha
  have hpair : ∀ k : Fin m, ∃ η₁ η₂ : ℝ,
      r ⟨offset + 2 * k.val, by omega⟩ < η₁ ∧ η₁ < η₂ ∧
        η₂ < r ⟨offset + 2 * k.val + 1, by omega⟩ ∧
        (Fr * (X - C (a : ℝ)) - 1).eval η₁ = 0 ∧
        (Fr * (X - C (a : ℝ)) - 1).eval η₂ = 0 := fun k ↦ by
    have ha_k : 2 + |Fr.eval (γ k)|⁻¹ < (a : ℝ) := by
      have hle := Finset.single_le_sum (f := fun j : Fin m ↦ 2 + |Fr.eval (γ j)|⁻¹)
        (fun j _ ↦ by positivity) (Finset.mem_univ k)
      exact lt_of_le_of_lt (hle.trans (Int.le_ceil A_sum)) ha_ceil
    exact pair_roots_between hr hprod hroot hle2 rfl (hodd_k k) ha_k
  choose η₁ η₂ hη_spec using hpair
  obtain ⟨hs_card, hs_prop⟩ := finset_card_two_mul_of_pairs hdm hr hle2 hm2 hη_spec
  exact ⟨_, hs_card, hs_prop⟩

private lemma exists_real_roots_F_mul_X_sub_C_sub_one {F : ℤ[X]} (hF_mon : F.Monic)
    (hF_deg : 1 ≤ F.natDegree) (hF_sp : (F.map (Int.castRingHom ℝ)).Splits)
    (hF_sep : (F.map (Int.castRingHom ℝ)).Separable)
    (hF_roots : ∀ x : ℝ, aeval x F = 0 → x ∈ Set.Icc (-2 : ℝ) 2)
    (hF_par : Odd (F.natDegree + 1) ∨ F.eval (-2) ≠ 0) :
    ∃ A : ℤ, 3 ≤ A ∧ ∀ a : ℤ, A < a →
      (F * (X - C a) - 1).Monic ∧
      (F * (X - C a) - 1).natDegree = F.natDegree + 1 ∧
      ((F * (X - C a) - 1).map (Int.castRingHom ℝ)).Splits ∧
      ((F * (X - C a) - 1).map (Int.castRingHom ℝ)).Separable ∧
      ∃ η : ℝ, η ∈ Set.Ioo (a : ℝ) (a + 1) ∧ aeval η (F * (X - C a) - 1) = 0 ∧
      ∀ w : ℝ, w ≠ η → aeval w (F * (X - C a) - 1) = 0 → w ∈ Set.Ioo (-2 : ℝ) 2 := by
  classical
  set d : ℕ := F.natDegree
  set Fr : ℝ[X] := F.map (Int.castRingHom ℝ)
  have hFr_mon : Fr.Monic := hF_mon.map _
  have hFr_deg : Fr.natDegree = d := hF_mon.natDegree_map _
  have hFr_nd : Fr.roots.Nodup := nodup_roots hF_sep
  have hcard : Fr.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hFr_nd, ← hF_sp.natDegree_eq_card_roots, hFr_deg]
  let β : Fin d ≃o Fr.roots.toFinset := Fr.roots.toFinset.orderIsoOfFin hcard
  let r : Fin d → ℝ := fun i ↦ (β i).1
  have hr : StrictMono r := fun i j hij ↦ β.strictMono hij
  have hroot : ∀ i : Fin d, Fr.eval (r i) = 0 := fun i ↦
    (mem_roots hFr_mon.ne_zero).mp (Multiset.mem_toFinset.mp (β i).2)
  have hIcc : ∀ i : Fin d, r i ∈ Set.Icc (-2 : ℝ) 2 := fun i ↦
    hF_roots (r i) ((aeval_real_eq_eval_map F (r i)).trans (hroot i))
  have hm2 : ∀ i : Fin d, -2 ≤ r i := fun i ↦ (hIcc i).1
  have hle2 : ∀ i : Fin d, r i ≤ 2 := fun i ↦ (hIcc i).2
  have hprod : ∀ x : ℝ, Fr.eval x = ∏ i : Fin d, (x - r i) := fun x ↦ by
    rw [hF_sp.eval_eq_prod_roots_of_monic hFr_mon, ← Multiset.dedup_eq_self.mpr hFr_nd,
      ← Multiset.toFinset_val,
      ← Finset.prod_eq_multiset_prod (s := Fr.roots.toFinset) (f := fun y ↦ x - y),
      ← Finset.prod_coe_sort]
    exact (Equiv.prod_comp β.toEquiv (fun y : Fr.roots.toFinset ↦ x - (y : ℝ))).symm
  have htop : ∀ a : ℤ, 3 ≤ a → ∃ η ∈ Set.Ioo (a : ℝ) (a + 1),
      (Fr * (X - C (a : ℝ)) - 1).eval η = 0 := fun a ha3 ↦ by
    set Rr : ℝ[X] := Fr * (X - C (a : ℝ)) - 1
    have hRr_a : Rr.eval (a : ℝ) < 0 := by
      simp only [Rr, eval_sub, eval_mul, eval_X, eval_C, eval_one, sub_self, mul_zero, zero_sub]
      norm_num
    have ha_real : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
    have hFr_ge : (2 : ℝ) ^ d ≤ Fr.eval ((a : ℝ) + 1) := by
      rw [hprod]
      calc (2 : ℝ) ^ d = ∏ _ : Fin d, (2 : ℝ) := by simp
        _ ≤ ∏ i : Fin d, ((a : ℝ) + 1 - r i) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ ?_
            linarith [hle2 i]
    have h2_lt : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
    have hRr_a1 : 0 < Rr.eval ((a : ℝ) + 1) := by
      simp only [Rr, eval_sub, eval_mul, eval_X, eval_C, eval_one]
      linarith
    exact exists_root_Ioo_of_neg_pos (by linarith) hRr_a hRr_a1
  rcases Nat.even_or_odd (d + 1) with hev | hodd_t
  · have hFm2 : F.eval (-2) ≠ 0 := hF_par.resolve_left (Nat.not_odd_iff_even.mpr hev)
    have hm2_lt : ∀ i : Fin d, -2 < r i := fun i ↦ lt_of_le_of_ne (hm2 i) fun h ↦ by
      have hev_r : Fr.eval (-2) = 0 := h ▸ hroot i
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, ← eq_intCast (Int.castRingHom ℝ) (-2),
        eval_map, eval₂_hom, eq_intCast, Int.cast_eq_zero] at hev_r
      exact hFm2 hev_r
    have hodd_d : Odd d := by obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
    have hFr_m2_neg : Fr.eval (-2) < 0 :=
      eval_neg_of_sep_index hprod (Nat.zero_le d) hodd_d (fun i hi ↦ by omega) fun i _ ↦ hm2_lt i
    have hF_m2_le : F.eval (-2) ≤ -1 := by
      have hcast : ((F.eval (-2) : ℤ) : ℝ) < 0 := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, ← eq_intCast (Int.castRingHom ℝ) (-2),
          eval_map, eval₂_hom, eq_intCast] at hFr_m2_neg
        exact hFr_m2_neg
      have hint : F.eval (-2) < 0 := by exact_mod_cast hcast
      omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 + 2 * m = d :=
      ⟨(d - 1) / 2, by obtain ⟨k, hk⟩ := hodd_d; omega⟩
    obtain ⟨A, hA3, hA⟩ := exists_pair_roots_finset_of_offset hm hr hprod hroot hm2 hle2
      (fun k ↦ ⟨m - k.val - 1, by omega⟩)
    refine ⟨A, hA3, fun a ha ↦ ?_⟩
    have ha3 : 3 ≤ a := hA3.trans ha.le
    obtain ⟨s_pair, hs_card, hs_prop⟩ := hA a ha
    have hm2_pos : 0 < d := by omega
    have hRr_m2 : 0 < (Fr * (X - C (a : ℝ)) - 1).eval (-2) := by
      have hev_m2 : Fr.eval (-2) ≤ -1 := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, ← eq_intCast (Int.castRingHom ℝ) (-2),
          eval_map, eval₂_hom, eq_intCast]
        exact_mod_cast hF_m2_le
      have ha_real3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
      simp only [eval_sub, eval_mul, eval_X, eval_C, eval_one]
      nlinarith
    have hRr_r0 : (Fr * (X - C (a : ℝ)) - 1).eval (r ⟨0, hm2_pos⟩) < 0 := by
      simp only [eval_sub, eval_mul, eval_X, eval_C, eval_one, hroot ⟨0, hm2_pos⟩, zero_mul,
        zero_sub]
      norm_num
    obtain ⟨η₀, hη₀_mem, hη₀_eq⟩ := exists_root_Ioo_of_pos_neg (hm2_lt ⟨0, hm2_pos⟩) hRr_m2 hRr_r0
    obtain ⟨η_top, hη_top_mem, hη_top_eq⟩ := htop a ha3
    have hη₀_not : η₀ ∉ s_pair := fun hmem ↦ by
      have hlt := (hs_prop η₀ hmem).2.2.2 hm2_pos rfl
      exact lt_asymm hlt hη₀_mem.2
    set s_in : Finset ℝ := insert η₀ s_pair
    have hs_in_card : s_in.card = d := by
      rw [Finset.card_insert_of_notMem hη₀_not, hs_card]; omega
    have hs_in_roots : ∀ x ∈ s_in, (Fr * (X - C (a : ℝ)) - 1).eval x = 0 := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx_p
      · exact hη₀_eq
      · exact (hs_prop x hx_p).1
    have hs_in_lt2 : ∀ x ∈ s_in, x ∈ Set.Ioo (-2 : ℝ) 2 := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx_p
      · exact ⟨hη₀_mem.1, hη₀_mem.2.trans_le (hle2 ⟨0, hm2_pos⟩)⟩
      · exact ⟨(hs_prop x hx_p).2.1, (hs_prop x hx_p).2.2.1⟩
    exact finish_real_roots hF_mon hF_deg ha3 hs_in_card hs_in_roots hs_in_lt2
      hη_top_mem hη_top_eq
  · have hev_d : Even d := by obtain ⟨k, hk⟩ := hodd_t; exact ⟨k, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 + 2 * m = d :=
      ⟨d / 2, by obtain ⟨k, hk⟩ := hev_d; omega⟩
    obtain ⟨A, hA3, hA⟩ := exists_pair_roots_finset_of_offset hm hr hprod hroot hm2 hle2
      (fun k ↦ ⟨m - k.val - 1, by omega⟩)
    refine ⟨A, hA3, fun a ha ↦ ?_⟩
    have ha3 : 3 ≤ a := hA3.trans ha.le
    obtain ⟨s_in, hs_card, hs_prop⟩ := hA a ha
    obtain ⟨η_top, hη_top_mem, hη_top_eq⟩ := htop a ha3
    have hs_in_card : s_in.card = d := by rw [hs_card]; omega
    have hs_in_roots : ∀ x ∈ s_in, (Fr * (X - C (a : ℝ)) - 1).eval x = 0 := fun x hx ↦
      (hs_prop x hx).1
    have hs_in_lt2 : ∀ x ∈ s_in, x ∈ Set.Ioo (-2 : ℝ) 2 := fun x hx ↦
      ⟨(hs_prop x hx).2.1, (hs_prop x hx).2.2.1⟩
    exact finish_real_roots hF_mon hF_deg ha3 hs_in_card hs_in_roots hs_in_lt2
      hη_top_mem hη_top_eq

private lemma two_le_natDegree_minpoly_of_mem_Ioo_int {η : ℝ} {a : ℤ}
    (hη_int : IsIntegral ℤ η) (hη_mem : η ∈ Set.Ioo (a : ℝ) (a + 1)) :
    2 ≤ (minpoly ℤ η).natDegree := by
  set M := minpoly ℤ η
  have hM_mon : M.Monic := minpoly.monic hη_int
  have hM_pos : 0 < M.natDegree := minpoly.natDegree_pos hη_int
  by_contra! hlt
  have hdeg1 : M.natDegree = 1 := by omega
  have hM_eq : M = X + C (M.coeff 0) := by
    ext i
    rcases i with _ | _ | i
    · simp
    · change M.coeff 1 = (X + C (M.coeff 0)).coeff 1
      rw [coeff_add, coeff_X_one, coeff_C_succ, add_zero, ← hdeg1]
      exact hM_mon.leadingCoeff
    · change M.coeff (i + 2) = (X + C (M.coeff 0)).coeff (i + 2)
      simp only [coeff_add, coeff_X, coeff_C]
      rw [coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < i + 2)]
      simp
  have hev := minpoly.aeval ℤ η
  rw [show minpoly ℤ η = M from rfl, hM_eq, map_add, aeval_X, aeval_C, eq_intCast] at hev
  have hη_eq : η = ((-M.coeff 0 : ℤ) : ℝ) := by push_cast; linarith
  rw [hη_eq] at hη_mem
  have hlt1 : a < -M.coeff 0 := by exact_mod_cast hη_mem.1
  have hlt2 : -M.coeff 0 < a + 1 := by exact_mod_cast hη_mem.2
  omega

private lemma exists_irreducible_F_mul_X_sub_C_sub_one {F : ℤ[X]} (hF_mon : F.Monic)
    (hF_deg : 1 ≤ F.natDegree) (hF_sp : (F.map (Int.castRingHom ℝ)).Splits)
    (hF_sep : (F.map (Int.castRingHom ℝ)).Separable)
    (hF_roots : ∀ x : ℝ, aeval x F = 0 → x ∈ Set.Icc (-2 : ℝ) 2)
    (hF_par : Odd (F.natDegree + 1) ∨ F.eval (-2) ≠ 0) :
    ∃ B : ℤ, 3 ≤ B ∧ ∀ a : ℤ, B < a →
      (F * (X - C a) - 1).Monic ∧
      (F * (X - C a) - 1).natDegree = F.natDegree + 1 ∧
      Irreducible ((F * (X - C a) - 1).map (Int.castRingHom ℚ)) ∧
      ((F * (X - C a) - 1).map (Int.castRingHom ℝ)).Splits ∧
      ∃ η : ℝ, 2 < η ∧ aeval η (F * (X - C a) - 1) = 0 ∧
      ∀ w : ℝ, w ≠ η → aeval w (F * (X - C a) - 1) = 0 → w ∈ Set.Ioo (-2 : ℝ) 2 := by
  classical
  obtain ⟨A, hA3, hA⟩ := exists_real_roots_F_mul_X_sub_C_sub_one hF_mon hF_deg hF_sp hF_sep
    hF_roots hF_par
  set t : ℕ := F.natDegree + 1
  let R : ℤ → ℤ[X] := fun a ↦ F * (X - C a) - 1
  let S_bad : Set ℤ := {a : ℤ | A < a ∧ ¬ Irreducible ((R a).map (Int.castRingHom ℚ))}
  have h_ex_η : ∀ a : ℤ, A < a → ∃ η : ℝ, η ∈ Set.Ioo (a : ℝ) (a + 1) ∧ aeval η (R a) = 0 :=
    fun a ha ↦ let ⟨η, h1, h2, _⟩ := (hA a ha).2.2.2.2; ⟨η, h1, h2⟩
  let η_of : ℤ → ℝ := fun a ↦ if ha : A < a then (h_ex_η a ha).choose else 0
  have hη_prop : ∀ a : ℤ, ∀ ha : A < a,
      η_of a ∈ Set.Ioo (a : ℝ) (a + 1) ∧ aeval (η_of a) (R a) = 0 := fun a ha ↦ by
    dsimp only [η_of]
    split_ifs
    exact (h_ex_η a ha).choose_spec
  have h_ex_Q : ∀ a : ℤ, A < a → ∃ Q : ℤ[X], R a = minpoly ℤ (η_of a) * Q := fun a ha ↦
    minpoly.isIntegrallyClosed_dvd ⟨R a, (hA a ha).1, (hη_prop a ha).2⟩ (hη_prop a ha).2
  let Q_of : ℤ → ℤ[X] := fun a ↦ if ha : A < a then (h_ex_Q a ha).choose else 1
  have hQ_eq : ∀ a : ℤ, ∀ ha : A < a, R a = minpoly ℤ (η_of a) * Q_of a := fun a ha ↦ by
    dsimp only [Q_of]
    split_ifs
    exact (h_ex_Q a ha).choose_spec
  set C_bd : ℕ := 2 ^ (t - 2) * (t - 2).choose ((t - 2) / 2)
  have hQ_box : ∀ a ∈ S_bad,
      Q_of a ∈ {q : ℤ[X] | q.natDegree ≤ t - 2 ∧ ∀ i : ℕ, |q.coeff i| ≤ (C_bd : ℤ)} := by
    intro a ha
    rw [Set.mem_ofPred_eq] at ha
    rcases ha with ⟨haA, ha_red⟩
    obtain ⟨hR_mon, hR_deg, hR_sp, hR_sep, hR_ex⟩ := hA a haA
    obtain ⟨hη_mem, hη_root⟩ := hη_prop a haA
    have hη_int : IsIntegral ℤ (η_of a) := ⟨R a, hR_mon, hη_root⟩
    set M := minpoly ℤ (η_of a)
    set Q := Q_of a
    have hRQ : R a = M * Q := hQ_eq a haA
    have hM_mon : M.Monic := minpoly.monic hη_int
    have hQ_mon : Q.Monic := hM_mon.of_mul_monic_left (hRQ ▸ hR_mon)
    have hM_deg2 : 2 ≤ M.natDegree := two_le_natDegree_minpoly_of_mem_Ioo_int hη_int hη_mem
    have hdeg_sum : M.natDegree + Q.natDegree = t := by
      rw [← hM_mon.natDegree_mul hQ_mon, ← hRQ, hR_deg]
    have hQ_le : Q.natDegree ≤ t - 2 := by omega
    have hQ_pos : 1 ≤ Q.natDegree := by
      by_contra! h0
      have hQ0 : Q.natDegree = 0 := by omega
      have hQ1 : Q = 1 := eq_one_of_monic_natDegree_zero hQ_mon hQ0
      rw [hQ1, mul_one] at hRQ
      have hM_irr : Irreducible (M.map (Int.castRingHom ℚ)) := by
        rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
          ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hη_int]
        exact minpoly.irreducible hη_int.tower_top
      exact ha_red (hRQ ▸ hM_irr)
    set Rr := (R a).map (Int.castRingHom ℝ)
    set Mr := M.map (Int.castRingHom ℝ)
    set Qr := Q.map (Int.castRingHom ℝ)
    have hRr_eq : Rr = Mr * Qr := by rw [← Polynomial.map_mul, ← hRQ]
    have hQ_sp : Qr.Splits := hR_sp.of_dvd (hR_mon.map _).ne_zero
      ⟨Mr, by rw [hRr_eq, mul_comm]⟩
    have hQr_roots : ∀ x ∈ Qr.roots, ‖x‖ ≤ (2 : ℝ) := fun x hx ↦ by
      have hRr_roots : Rr.roots = Mr.roots + Qr.roots := by
        rw [hRr_eq]
        exact roots_mul (mul_ne_zero (hM_mon.map _).ne_zero (hQ_mon.map _).ne_zero)
      have hx_Rr : x ∈ Rr.roots := hRr_roots ▸ Multiset.mem_add.mpr (Or.inr hx)
      have hη_Mr : η_of a ∈ Mr.roots := by
        rw [mem_roots (hM_mon.map _).ne_zero, IsRoot.def, ← aeval_real_eq_eval_map]
        exact minpoly.aeval ℤ (η_of a)
      have hx_ne : x ≠ η_of a := by
        intro heq
        have hx' : η_of a ∈ Qr.roots := heq ▸ hx
        have hcount : 2 ≤ Multiset.count (η_of a) Rr.roots := by
          rw [hRr_roots, Multiset.count_add]
          have h1 := Multiset.count_pos.mpr hη_Mr
          have h2 := Multiset.count_pos.mpr hx'
          omega
        have hnd := Multiset.nodup_iff_count_le_one.mp (nodup_roots hR_sep) (η_of a)
        omega
      have hx_root : aeval x (R a) = 0 :=
        (aeval_real_eq_eval_map (R a) x).trans ((mem_roots (hR_mon.map _).ne_zero).mp hx_Rr)
      obtain ⟨η', hη'_mem, hη'_root, hothers⟩ := hR_ex
      have hη_eq : η_of a = η' := by
        by_contra hne
        have := (hothers (η_of a) hne hη_root).2
        have h3 : (3 : ℝ) < a := by exact_mod_cast lt_of_le_of_lt hA3 haA
        linarith [hη_mem.1]
      have hx_Ioo := hothers x (hη_eq ▸ hx_ne) hx_root
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩
    refine ⟨hQ_le, fun i ↦ ?_⟩
    have hbdd := coeff_bdd_of_roots_le (Int.castRingHom ℝ) hQ_mon hQ_sp hQ_le hQr_roots i
    rw [coeff_map, eq_intCast, Real.norm_eq_abs, max_eq_left (by norm_num : (1 : ℝ) ≤ 2)] at hbdd
    have hcast : ((|Q.coeff i| : ℤ) : ℝ) ≤ (C_bd : ℝ) := by
      simpa [C_bd, Int.cast_abs] using hbdd
    exact_mod_cast hcast
  have hQ_inj : Set.InjOn Q_of S_bad := fun a₁ ha₁ a₂ ha₂ hQ12 ↦ by
    rw [Set.mem_ofPred_eq] at ha₁ ha₂
    have ha₁A := ha₁.1
    have ha₂A := ha₂.1
    have hR₁_mon := (hA a₁ ha₁A).1
    have hR₁_sp := (hA a₁ ha₁A).2.2.1
    have hR₂_mon := (hA a₂ ha₂A).1
    have hη₁_int : IsIntegral ℤ (η_of a₁) := ⟨R a₁, hR₁_mon, (hη_prop a₁ ha₁A).2⟩
    have hM₁_mon : (minpoly ℤ (η_of a₁)).Monic := minpoly.monic hη₁_int
    have hQ₁_mon : (Q_of a₁).Monic := hM₁_mon.of_mul_monic_left ((hQ_eq a₁ ha₁A) ▸ hR₁_mon)
    have hQ₁_pos : 1 ≤ (Q_of a₁).natDegree := by
      by_contra! h0
      have hQ1 := eq_one_of_monic_natDegree_zero hQ₁_mon (by omega)
      have hRQ := hQ_eq a₁ ha₁A
      rw [hQ1, mul_one] at hRQ
      have hM_irr : Irreducible ((minpoly ℤ (η_of a₁)).map (Int.castRingHom ℚ)) := by
        rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
          ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hη₁_int]
        exact minpoly.irreducible hη₁_int.tower_top
      exact ha₁.2 (hRQ ▸ hM_irr)
    set Qr₁ := (Q_of a₁).map (Int.castRingHom ℝ)
    have hQ₁_sp : Qr₁.Splits := hR₁_sp.of_dvd (hR₁_mon.map _).ne_zero
      ⟨(minpoly ℤ (η_of a₁)).map (Int.castRingHom ℝ), by
        rw [← Polynomial.map_mul, mul_comm (Q_of a₁), ← hQ_eq a₁ ha₁A]⟩
    have hroots_pos : 0 < Qr₁.roots.card := by
      rw [← hQ₁_sp.natDegree_eq_card_roots, hQ₁_mon.natDegree_map]
      exact hQ₁_pos
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hroots_pos
    have hx_root₁ : aeval x (Q_of a₁) = 0 :=
      (aeval_real_eq_eval_map (Q_of a₁) x).trans ((mem_roots (hQ₁_mon.map _).ne_zero).mp hx)
    have hx_root₂ : aeval x (Q_of a₂) = 0 := hQ12 ▸ hx_root₁
    have hx_R₁ : aeval x (R a₁) = 0 := by
      rw [hQ_eq a₁ ha₁A, map_mul, hx_root₁, mul_zero]
    have hx_R₂ : aeval x (R a₂) = 0 := by
      rw [hQ_eq a₂ ha₂A, map_mul, hx_root₂, mul_zero]
    have heq₁ : aeval x F * (x - (a₁ : ℝ)) = 1 := by
      have h := hx_R₁
      simp only [R, map_sub, map_mul, aeval_X, aeval_C, map_one, sub_eq_zero] at h
      simpa [eq_intCast] using h
    have heq₂ : aeval x F * (x - (a₂ : ℝ)) = 1 := by
      have h := hx_R₂
      simp only [R, map_sub, map_mul, aeval_X, aeval_C, map_one, sub_eq_zero] at h
      simpa [eq_intCast] using h
    have hFx_ne : aeval x F ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at heq₁; exact zero_ne_one heq₁
    have hsub_eq : x - (a₁ : ℝ) = x - (a₂ : ℝ) := mul_left_cancel₀ hFx_ne (heq₁.trans heq₂.symm)
    exact Int.cast_injective (α := ℝ) (by linarith)
  have h_fin_box :
      {q : ℤ[X] | q.natDegree ≤ t - 2 ∧ ∀ i : ℕ, |q.coeff i| ≤ (C_bd : ℤ)}.Finite :=
    TauCeti.Polynomial.finite_setOf_natDegree_le_abs_intCoeff_le (t - 2) C_bd
  have h_fin_bad : S_bad.Finite :=
    (h_fin_box.subset (Set.image_subset_iff.mpr hQ_box)).of_finite_image hQ_inj
  obtain ⟨b, hb⟩ := h_fin_bad.bddAbove
  refine ⟨max A b, le_max_of_le_left hA3, fun a ha ↦ ?_⟩
  have haA : A < a := lt_of_le_of_lt (le_max_left A b) ha
  have ha_not_bad : a ∉ S_bad := fun hmem ↦ by
    have := hb hmem
    have := lt_of_le_of_lt (le_max_right A b) ha
    omega
  have ha_irr : Irreducible ((R a).map (Int.castRingHom ℚ)) := by
    by_contra hnot
    exact ha_not_bad ⟨haA, hnot⟩
  obtain ⟨hR_mon, hR_deg, hR_sp, _, η, hη_mem, hη_root, hothers⟩ := hA a haA
  have hη_gt2 : 2 < η := by
    have h3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast le_trans hA3 haA.le
    linarith [hη_mem.1]
  exact ⟨hR_mon, hR_deg, ha_irr, hR_sp, η, hη_gt2, hη_root, hothers⟩

private lemma isAlgebraicUnit_pow_sub_one_of_salemTracePoly {n t : ℕ} (hn1 : 1 ≤ n)
    (h_par : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ (n + 1)) ^ t = -1) {F : ℤ[X]} {a : ℤ} {α : ℝ}
    (hα : α.IsSalem) (hT : salemTracePoly α = F * (X - C a) - 1)
    (hdeg : (F * (X - C a) - 1).natDegree = t)
    (hF_eval : ∀ ζ : ℂ, ζ ^ n = 1 → aeval (ζ + ζ⁻¹) F = 0) :
    IsAlgebraicUnit (α ^ n - 1) := by
  rw [hα.isAlgebraicUnit_pow_sub_one_iff_norm hn1, hα.norm_pow_sub_one_eq_resultant hn1]
  suffices hres : ((minpoly ℤ α).resultant (X ^ n - 1) : ℂ) = (-1 : ℂ) by
    have hint : (minpoly ℤ α).resultant (X ^ n - 1) = -1 := by exact_mod_cast hres
    rw [hint, Int.cast_neg, Int.cast_one]
  rw [hα.cast_resultant_X_pow_sub_one hn1]
  obtain ⟨hmin_eq, -, -, -⟩ := hα.spec_of_salemTracePoly_eq hT
  rw [hdeg] at hmin_eq
  set R : ℤ[X] := F * (X - C a) - 1
  set U : Finset ℂ := (X ^ n - 1 : ℂ[X]).roots.toFinset
  have hQ_mon : (X ^ n - 1 : ℂ[X]).Monic := by
    rw [← C_1]; exact monic_X_pow_sub_C 1 (by omega)
  have hQ_sep : (X ^ n - 1 : ℂ[X]).Separable := by
    rw [← C_1]; exact separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr (by omega)) one_ne_zero
  have hQ_nd : (X ^ n - 1 : ℂ[X]).roots.Nodup := nodup_roots hQ_sep
  have hQ_sp : (X ^ n - 1 : ℂ[X]).Splits := IsAlgClosed.splits _
  have hQ_deg : (X ^ n - 1 : ℂ[X]).natDegree = n := by
    rw [← C_1, natDegree_X_pow_sub_C]
  have hU_card : U.card = n := by
    rw [Multiset.toFinset_card_of_nodup hQ_nd, ← hQ_sp.natDegree_eq_card_roots, hQ_deg]
  have hQ_c0 : (X ^ n - 1 : ℂ[X]).coeff 0 = -1 := by
    rw [coeff_sub, coeff_X_pow, ite_eq_right (by omega : 0 ≠ n), coeff_one, ite_eq_left rfl,
      zero_sub]
  have hU_prod : ∏ ζ ∈ U, ζ = (-1 : ℂ) ^ (n + 1) := by
    have hvieta := hQ_sp.coeff_zero_eq_prod_roots_of_monic hQ_mon
    have hprod_eq : (X ^ n - 1 : ℂ[X]).roots.prod = ∏ ζ ∈ U, ζ := by
      symm
      rw [Finset.prod_eq_multiset_prod]
      simp [U, Multiset.dedup_eq_self.mpr hQ_nd]
    rw [hQ_c0, hQ_deg, hprod_eq] at hvieta
    calc ∏ ζ ∈ U, ζ
        = ((-1 : ℂ) * (-1 : ℂ)) ^ n * ∏ ζ ∈ U, ζ := by norm_num
      _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * ∏ ζ ∈ U, ζ) := by rw [mul_pow, mul_assoc]
      _ = (-1 : ℂ) ^ n * (-1 : ℂ) := by rw [← hvieta]
      _ = (-1 : ℂ) ^ (n + 1) := by rw [pow_succ]
  have hterm : ∀ ζ ∈ U, ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval ζ = -(ζ ^ t) := by
    intro ζ hζ
    have hζ_pow : ζ ^ n = 1 := by
      have hrt := (mem_roots hQ_mon.ne_zero).mp (Multiset.mem_toFinset.mp hζ)
      simpa [IsRoot.def, sub_eq_zero] using hrt
    have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hζ_pow; exact zero_ne_one hζ_pow
    have hR_degC : (R.map (Int.castRingHom ℂ)).natDegree ≤ t := natDegree_map_le.trans hdeg.le
    rw [hmin_eq, Polynomial.reciprocalLift_map, eval_reciprocalLift hR_degC hζ0,
      eval_map_intCast_aux]
    have hR_eval : aeval (ζ + ζ⁻¹) R = -1 := by
      simp only [R, map_sub, map_mul, aeval_X, map_one, hF_eval ζ hζ_pow, zero_mul, zero_sub]
    rw [hR_eval, mul_neg_one]
  calc ∏ ζ ∈ U, ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval ζ
      = ∏ ζ ∈ U, ((-1 : ℂ) * ζ ^ t) := Finset.prod_congr rfl fun ζ hζ ↦ by
          rw [hterm ζ hζ]; ring
    _ = (∏ _ ∈ U, (-1 : ℂ)) * (∏ ζ ∈ U, ζ) ^ t := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ (n + 1)) ^ t := by
          rw [Finset.prod_const, hU_card, hU_prod]
    _ = -1 := h_par
where
  eval_map_intCast_aux (p : ℤ[X]) (z : ℂ) :
      (p.map (Int.castRingHom ℂ)).eval z = aeval z p :=
    (aeval_complex_eq_eval_map p z).symm

end PrivateHelpers

section OddAndEvenConstructions

private lemma isCoprime_map_rat_X_sub_two_of_roots_Ioo {P : ℤ[X]}
    (hP_roots : ∀ z : ℂ, aeval z P = 0 → z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2) :
    IsCoprime (P.map (Int.castRingHom ℚ)) ((X - 2 : ℤ[X]).map (Int.castRingHom ℚ)) := by
  rw [isCoprime_map_rat_iff_aeval_complex_ne_zero]
  rintro z ⟨hzP, hz2⟩
  have hz_eq : z = 2 := sub_eq_zero.mp (by simpa [map_ofNat] using hz2)
  have hmem := (hP_roots z hzP).2
  rw [hz_eq, Complex.re_ofNat] at hmem
  linarith [hmem.2]

private lemma isCoprime_map_rat_X_sq_sub_four_of_roots_Ioo {P : ℤ[X]}
    (hP_roots : ∀ z : ℂ, aeval z P = 0 → z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2) :
    IsCoprime (P.map (Int.castRingHom ℚ)) ((X ^ 2 - 4 : ℤ[X]).map (Int.castRingHom ℚ)) := by
  rw [isCoprime_map_rat_iff_aeval_complex_ne_zero]
  rintro z ⟨hzP, hz4⟩
  have hz_sq : z ^ 2 = 4 := sub_eq_zero.mp (by simpa [map_ofNat] using hz4)
  have hmem := (hP_roots z hzP).2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by norm_num; exact hz_sq : z ^ 2 = 2 ^ 2) with rfl | rfl
  · norm_num at hmem
  · norm_num at hmem

private lemma splits_map_real_of_roots_im_zero {D : ℤ[X]}
    (hD_roots : ∀ z : ℂ, aeval z D = 0 → z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2) :
    (D.map (Int.castRingHom ℝ)).Splits := by
  refine Splits.of_splits_algebraMap (IsAlgClosed.splits ((D.map (Int.castRingHom ℝ)).map
    (algebraMap ℝ ℂ))) fun z hz ↦ ?_
  have hz_D : aeval z D = 0 := by
    have hz' := aeval_eq_zero_of_mem_rootSet hz
    rw [aeval_def, eval₂_map] at hz'
    simpa [aeval_def, RingHom.ext_int ((algebraMap ℝ ℂ).comp (Int.castRingHom ℝ))
      (algebraMap ℤ ℂ)] using hz'
  exact ⟨z.re, Complex.ext rfl (hD_roots z hz_D).1.symm⟩

/-- Trace-polynomial construction for odd exponents `n`: under the stated monicity, separability,
degree, root-location, and coprimality hypotheses on `D`, for all sufficiently large integers `a`
the polynomial `Polynomial.traceConstructionOdd n D a` has degree `t` and is the Salem trace
polynomial of a Salem number `α` for which `α ^ n - 1` is an algebraic unit. -/
theorem salem_trace_construction_odd {n t : ℕ} (hn1 : 1 ≤ n) (hn_odd : Odd n)
    (ht : (n + 3) / 2 ≤ t) {D : ℤ[X]} (hD_mon : D.Monic)
    (hD_sep : (D.map (Int.castRingHom ℚ)).Separable) (hD_deg : D.natDegree = t - (n + 3) / 2)
    (hD_roots : ∀ z : ℂ, aeval z D = 0 → z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2)
    (hD_cop : IsCoprime (D.map (Int.castRingHom ℚ))
      ((cyclotomicTracePoly n).map (Int.castRingHom ℚ))) :
    ∃ B : ℤ, ∀ a : ℤ, B < a →
      (Polynomial.traceConstructionOdd n D a).natDegree = t ∧
      ∃ α : ℝ, α.IsSalem ∧ salemTracePoly α = Polynomial.traceConstructionOdd n D a ∧
        IsAlgebraicUnit (α ^ n - 1) := by
  set F : ℤ[X] := cyclotomicTracePoly n * (X - 2) * D
  have h2_mon : (X - 2 : ℤ[X]).Monic := by
    rw [← C_ofNat]; exact monic_X_sub_C (2 : ℤ)
  have hCn_mon : (cyclotomicTracePoly n).Monic := monic_cyclotomicTracePoly hn1
  have hF_mon : F.Monic := (hCn_mon.mul h2_mon).mul hD_mon
  have h2_deg : (X - 2 : ℤ[X]).natDegree = 1 := by
    rw [← C_ofNat, natDegree_X_sub_C]
  have ht_ge2 : 2 ≤ t := by obtain ⟨k, rfl⟩ := hn_odd; omega
  have hF_deg_eq : F.natDegree = t - 1 := by
    rw [show F = cyclotomicTracePoly n * (X - 2) * D from rfl,
      (hCn_mon.mul h2_mon).natDegree_mul hD_mon, hCn_mon.natDegree_mul h2_mon,
      natDegree_cyclotomicTracePoly_of_odd hn_odd, h2_deg, hD_deg]
    obtain ⟨k, rfl⟩ := hn_odd
    omega
  have hF_deg1 : 1 ≤ F.natDegree := by omega
  have hF_deg_succ : F.natDegree + 1 = t := by omega
  have h2_sp : ((X - 2 : ℤ[X]).map (Int.castRingHom ℝ)).Splits := by
    rw [Polynomial.map_sub, map_X, Polynomial.map_ofNat, ← C_ofNat]
    exact Splits.X_sub_C _
  have hD_sp : (D.map (Int.castRingHom ℝ)).Splits := splits_map_real_of_roots_im_zero hD_roots
  have hF_sp : (F.map (Int.castRingHom ℝ)).Splits := by
    simp only [F, Polynomial.map_mul]
    exact ((splits_map_real_cyclotomicTracePoly hn1).mul h2_sp).mul hD_sp
  have h2_sep : ((X - 2 : ℤ[X]).map (Int.castRingHom ℝ)).Separable := by
    rw [Polynomial.map_sub, map_X, Polynomial.map_ofNat, ← C_ofNat]
    exact separable_X_sub_C
  have hD_sepR : (D.map (Int.castRingHom ℝ)).Separable := by
    rw [← map_real_rat_comp D]; exact hD_sep.map
  have hcop_Cn2 : IsCoprime ((cyclotomicTracePoly n).map (Int.castRingHom ℝ))
      ((X - 2 : ℤ[X]).map (Int.castRingHom ℝ)) := by
    rw [← map_real_rat_comp (cyclotomicTracePoly n), ← map_real_rat_comp (X - 2)]
    exact (isCoprime_map_rat_X_sub_two_of_roots_Ioo
      (fun _ hz ↦ im_eq_zero_and_re_mem_Ioo_of_aeval_cyclotomicTracePoly hn1 hz)).map
        (mapRingHom (algebraMap ℚ ℝ))
  have hcop_Cn2_D : IsCoprime
      ((cyclotomicTracePoly n * (X - 2) : ℤ[X]).map (Int.castRingHom ℝ))
      (D.map (Int.castRingHom ℝ)) := by
    rw [Polynomial.map_mul, ← map_real_rat_comp (cyclotomicTracePoly n),
      ← map_real_rat_comp (X - 2), ← map_real_rat_comp D, ← Polynomial.map_mul]
    exact ((hD_cop.symm).mul_left (isCoprime_map_rat_X_sub_two_of_roots_Ioo hD_roots).symm).map
      (mapRingHom (algebraMap ℚ ℝ))
  have hF_sep : (F.map (Int.castRingHom ℝ)).Separable := by
    simp only [F, Polynomial.map_mul]
    exact ((separable_map_real_cyclotomicTracePoly hn1).mul h2_sep hcop_Cn2).mul hD_sepR
      (by simpa [Polynomial.map_mul] using hcop_Cn2_D)
  have hF_roots : ∀ x : ℝ, aeval x F = 0 → x ∈ Set.Icc (-2 : ℝ) 2 := fun x hx ↦ by
    have hxC : aeval (x : ℂ) F = 0 := by rw [aeval_complex_ofReal, hx, Complex.ofReal_zero]
    simp only [F, map_mul, mul_eq_zero] at hxC
    rcases hxC with (hCn | hx2) | hD
    · have hI := (im_eq_zero_and_re_mem_Ioo_of_aeval_cyclotomicTracePoly hn1 hCn).2
      rw [Complex.ofReal_re] at hI
      exact ⟨hI.1.le, hI.2.le⟩
    · have hx2' : (x : ℂ) = 2 := sub_eq_zero.mp (by simpa [map_ofNat] using hx2)
      have hx2'' : x = 2 := by exact_mod_cast hx2'
      rw [hx2'']; norm_num
    · have hI := (hD_roots (x : ℂ) hD).2
      rw [Complex.ofReal_re] at hI
      exact ⟨hI.1.le, hI.2.le⟩
  have hF_m2 : F.eval (-2) ≠ 0 := fun hev ↦ by
    have haev : aeval ((-2 : ℤ) : ℂ) F = 0 := by
      rw [aeval_complex_eq_eval_map, ← eq_intCast (Int.castRingHom ℂ) (-2), eval_map, eval₂_hom,
        hev, map_zero]
    simp only [F, map_mul, mul_eq_zero] at haev
    rcases haev with (hCn | hm2) | hD
    · have hI := (im_eq_zero_and_re_mem_Ioo_of_aeval_cyclotomicTracePoly hn1 hCn).2
      norm_num at hI
    · have hm2' : ((-2 : ℤ) : ℂ) = 2 := sub_eq_zero.mp (by simpa [map_ofNat] using hm2)
      norm_num at hm2'
    · have hI := (hD_roots ((-2 : ℤ) : ℂ) hD).2
      norm_num at hI
  obtain ⟨B, -, hB⟩ := exists_irreducible_F_mul_X_sub_C_sub_one hF_mon hF_deg1 hF_sp hF_sep
    hF_roots (Or.inr hF_m2)
  refine ⟨B, fun a ha ↦ ?_⟩
  obtain ⟨hR_mon, hR_deg, hR_irr, hR_sp, η, hη_gt2, hη_root, hothers⟩ := hB a ha
  rw [hF_deg_succ] at hR_deg
  have hR_eq : traceConstructionOdd n D a = F * (X - C a) - 1 := traceConstructionOdd_def n D a
  rw [← hR_eq] at hR_mon hR_deg hR_irr hR_sp hη_root hothers
  obtain ⟨α, ⟨hα, hα_tr⟩, -⟩ := existsUnique_isSalem_of_tracePoly hR_mon (by omega : 2 ≤ _)
    hR_irr hR_sp hη_gt2 hη_root hothers
  have hF_eval_pow : ∀ ζ : ℂ, ζ ^ n = 1 → aeval (ζ + ζ⁻¹) F = 0 := fun ζ hζ ↦ by
    rcases eval_cyclotomicTracePoly_or_boundary_of_pow_eq_one hn1 hζ with rfl | ⟨hev, _⟩ | hCn
    · simp only [F, map_mul, map_sub, aeval_X, map_ofNat, mul_eq_zero]
      left; right; norm_num
    · exact absurd hev (Nat.not_even_iff_odd.mpr hn_odd)
    · simp only [F, map_mul, hCn, zero_mul]
  have hpar : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ (n + 1)) ^ t = -1 := by
    have hev_n1 : Even (n + 1) := hn_odd.add_one
    rw [hn_odd.neg_one_pow, hev_n1.neg_one_pow, one_pow, mul_one]
  refine ⟨hR_deg, α, hα, hα_tr, ?_⟩
  exact isAlgebraicUnit_pow_sub_one_of_salemTracePoly hn1 hpar hα (hR_eq ▸ hα_tr)
    (hR_eq ▸ hR_deg) hF_eval_pow

/-- Trace-polynomial construction for even exponents `n` and odd trace degrees `t`: under the
stated monicity, separability, degree, root-location, and coprimality hypotheses on `D`, for all
sufficiently large integers `a` the polynomial `Polynomial.traceConstructionEven n D a` has degree
`t` and is the Salem trace polynomial of a Salem number `α` for which `α ^ n - 1` is an algebraic
unit. -/
theorem salem_trace_construction_even {n t : ℕ} (hn1 : 1 ≤ n) (hn_even : Even n) (ht_odd : Odd t)
    (ht : (n + 4) / 2 ≤ t) {D : ℤ[X]} (hD_mon : D.Monic)
    (hD_sep : (D.map (Int.castRingHom ℚ)).Separable) (hD_deg : D.natDegree = t - (n + 4) / 2)
    (hD_roots : ∀ z : ℂ, aeval z D = 0 → z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2)
    (hD_cop : IsCoprime (D.map (Int.castRingHom ℚ))
      ((cyclotomicTracePoly n).map (Int.castRingHom ℚ))) :
    ∃ B : ℤ, ∀ a : ℤ, B < a →
      (Polynomial.traceConstructionEven n D a).natDegree = t ∧
      ∃ α : ℝ, α.IsSalem ∧ salemTracePoly α = Polynomial.traceConstructionEven n D a ∧
        IsAlgebraicUnit (α ^ n - 1) := by
  have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hn_even; omega
  set F : ℤ[X] := cyclotomicTracePoly n * (X ^ 2 - 4) * D
  have h4_mon : (X ^ 2 - 4 : ℤ[X]).Monic := by
    rw [← C_ofNat]; exact monic_X_pow_sub_C (4 : ℤ) two_ne_zero
  have hCn_mon : (cyclotomicTracePoly n).Monic := monic_cyclotomicTracePoly hn1
  have hF_mon : F.Monic := (hCn_mon.mul h4_mon).mul hD_mon
  have h4_deg : (X ^ 2 - 4 : ℤ[X]).natDegree = 2 := by
    rw [← C_ofNat, natDegree_X_pow_sub_C]
  have ht_ge3 : 3 ≤ t := by obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hn_even; omega
  have hF_deg_eq : F.natDegree = t - 1 := by
    rw [show F = cyclotomicTracePoly n * (X ^ 2 - 4) * D from rfl,
      (hCn_mon.mul h4_mon).natDegree_mul hD_mon, hCn_mon.natDegree_mul h4_mon,
      natDegree_cyclotomicTracePoly_of_even hn2 hn_even, h4_deg, hD_deg]
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hn_even
    omega
  have hF_deg1 : 1 ≤ F.natDegree := by omega
  have hF_deg_succ : F.natDegree + 1 = t := by omega
  have h4R_eq : (X ^ 2 - 4 : ℤ[X]).map (Int.castRingHom ℝ) = (X - C 2) * (X - C (-2)) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_ofNat, C_ofNat, C_neg,
      C_ofNat]
    ring
  have h4_sp : ((X ^ 2 - 4 : ℤ[X]).map (Int.castRingHom ℝ)).Splits := by
    rw [h4R_eq]; exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  have hD_sp : (D.map (Int.castRingHom ℝ)).Splits := splits_map_real_of_roots_im_zero hD_roots
  have hF_sp : (F.map (Int.castRingHom ℝ)).Splits := by
    simp only [F, Polynomial.map_mul]
    exact ((splits_map_real_cyclotomicTracePoly hn1).mul h4_sp).mul hD_sp
  have h4_sep : ((X ^ 2 - 4 : ℤ[X]).map (Int.castRingHom ℝ)).Separable := by
    rw [h4R_eq]
    refine separable_X_sub_C.mul separable_X_sub_C ⟨-C ((4 : ℝ)⁻¹), C ((4 : ℝ)⁻¹), ?_⟩
    calc -C (4 : ℝ)⁻¹ * (X - C 2) + C (4 : ℝ)⁻¹ * (X - C (-2))
        = C (4 : ℝ)⁻¹ * (C 2 - C (-2)) := by ring
      _ = C ((4 : ℝ)⁻¹ * (2 - (-2))) := by rw [← C_sub, ← C_mul]
      _ = 1 := by norm_num
  have hD_sepR : (D.map (Int.castRingHom ℝ)).Separable := by
    rw [← map_real_rat_comp D]; exact hD_sep.map
  have hcop_Cn4 : IsCoprime ((cyclotomicTracePoly n).map (Int.castRingHom ℝ))
      ((X ^ 2 - 4 : ℤ[X]).map (Int.castRingHom ℝ)) := by
    rw [← map_real_rat_comp (cyclotomicTracePoly n), ← map_real_rat_comp (X ^ 2 - 4)]
    exact (isCoprime_map_rat_X_sq_sub_four_of_roots_Ioo
      (fun _ hz ↦ im_eq_zero_and_re_mem_Ioo_of_aeval_cyclotomicTracePoly hn1 hz)).map
        (mapRingHom (algebraMap ℚ ℝ))
  have hcop_Cn4_D : IsCoprime
      ((cyclotomicTracePoly n * (X ^ 2 - 4) : ℤ[X]).map (Int.castRingHom ℝ))
      (D.map (Int.castRingHom ℝ)) := by
    rw [Polynomial.map_mul, ← map_real_rat_comp (cyclotomicTracePoly n),
      ← map_real_rat_comp (X ^ 2 - 4), ← map_real_rat_comp D, ← Polynomial.map_mul]
    exact ((hD_cop.symm).mul_left
      (isCoprime_map_rat_X_sq_sub_four_of_roots_Ioo hD_roots).symm).map
        (mapRingHom (algebraMap ℚ ℝ))
  have hF_sep : (F.map (Int.castRingHom ℝ)).Separable := by
    simp only [F, Polynomial.map_mul]
    exact ((separable_map_real_cyclotomicTracePoly hn1).mul h4_sep hcop_Cn4).mul hD_sepR
      (by simpa [Polynomial.map_mul] using hcop_Cn4_D)
  have hF_roots : ∀ x : ℝ, aeval x F = 0 → x ∈ Set.Icc (-2 : ℝ) 2 := fun x hx ↦ by
    have hxC : aeval (x : ℂ) F = 0 := by rw [aeval_complex_ofReal, hx, Complex.ofReal_zero]
    simp only [F, map_mul, mul_eq_zero] at hxC
    rcases hxC with (hCn | hx4) | hD
    · have hI := (im_eq_zero_and_re_mem_Ioo_of_aeval_cyclotomicTracePoly hn1 hCn).2
      rw [Complex.ofReal_re] at hI
      exact ⟨hI.1.le, hI.2.le⟩
    · have hx4' : (x : ℂ) ^ 2 = 4 := sub_eq_zero.mp (by simpa [map_ofNat] using hx4)
      have hx4'' : x ^ 2 = 2 ^ 2 := by
        have h : x ^ 2 = 4 := by exact_mod_cast hx4'
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx4'' with rfl | rfl <;> norm_num
    · have hI := (hD_roots (x : ℂ) hD).2
      rw [Complex.ofReal_re] at hI
      exact ⟨hI.1.le, hI.2.le⟩
  obtain ⟨B, -, hB⟩ := exists_irreducible_F_mul_X_sub_C_sub_one hF_mon hF_deg1 hF_sp hF_sep
    hF_roots (Or.inl (hF_deg_succ ▸ ht_odd))
  refine ⟨B, fun a ha ↦ ?_⟩
  obtain ⟨hR_mon, hR_deg, hR_irr, hR_sp, η, hη_gt2, hη_root, hothers⟩ := hB a ha
  rw [hF_deg_succ] at hR_deg
  have hR_eq : traceConstructionEven n D a = F * (X - C a) - 1 := traceConstructionEven_def n D a
  rw [← hR_eq] at hR_mon hR_deg hR_irr hR_sp hη_root hothers
  obtain ⟨α, ⟨hα, hα_tr⟩, -⟩ := existsUnique_isSalem_of_tracePoly hR_mon (by omega : 2 ≤ _)
    hR_irr hR_sp hη_gt2 hη_root hothers
  have hF_eval_pow : ∀ ζ : ℂ, ζ ^ n = 1 → aeval (ζ + ζ⁻¹) F = 0 := fun ζ hζ ↦ by
    rcases eval_cyclotomicTracePoly_or_boundary_of_pow_eq_one hn1 hζ with rfl | ⟨_, rfl⟩ | hCn
    · simp only [F, map_mul, map_sub, map_pow, aeval_X, map_ofNat, mul_eq_zero]
      left; right; norm_num
    · simp only [F, map_mul, map_sub, map_pow, aeval_X, map_ofNat, mul_eq_zero]
      left; right; norm_num
    · simp only [F, map_mul, hCn, zero_mul]
  have hpar : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ (n + 1)) ^ t = -1 := by
    have hodd_n1 : Odd (n + 1) := hn_even.add_one
    rw [hn_even.neg_one_pow, hodd_n1.neg_one_pow, ht_odd.neg_one_pow, one_mul]
  refine ⟨hR_deg, α, hα, hα_tr, ?_⟩
  exact isAlgebraicUnit_pow_sub_one_of_salemTracePoly hn1 hpar hα (hR_eq ▸ hα_tr)
    (hR_eq ▸ hR_deg) hF_eval_pow

private lemma infinite_of_traceConstruction {F : ℤ[X]} (hF_mon : F.Monic) {n t : ℕ}
    (h : ∃ B : ℤ, ∀ a : ℤ, B < a →
      (F * (X - C a) - 1).natDegree = t ∧
      ∃ α : ℝ, α.IsSalem ∧ salemTracePoly α = F * (X - C a) - 1 ∧
        IsAlgebraicUnit (α ^ n - 1)) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α ^ n - 1)} := by
  classical
  obtain ⟨B, hB⟩ := h
  let f : ℕ → ℝ := fun k ↦ (hB (B + 1 + k) (by omega)).2.choose
  have hf_spec : ∀ k : ℕ, (f k).IsSalem ∧
      salemTracePoly (f k) = F * (X - C (B + 1 + (k : ℤ))) - 1 ∧
      IsAlgebraicUnit ((f k) ^ n - 1) := fun k ↦
    (hB (B + 1 + k) (by omega)).2.choose_spec
  refine Set.infinite_of_injective_forall_mem (f := f) (fun k₁ k₂ hfk ↦ ?_) fun k ↦ ?_
  · obtain ⟨_, hT₁, _⟩ := hf_spec k₁
    obtain ⟨_, hT₂, _⟩ := hf_spec k₂
    have hpoly : F * (X - C (B + 1 + (k₁ : ℤ))) - 1 = F * (X - C (B + 1 + (k₂ : ℤ))) - 1 := by
      rw [← hT₁, ← hT₂, hfk]
    have hmul : F * (X - C (B + 1 + (k₁ : ℤ))) = F * (X - C (B + 1 + (k₂ : ℤ))) :=
      sub_left_inj.mp hpoly
    have hX : X - C (B + 1 + (k₁ : ℤ)) = X - C (B + 1 + (k₂ : ℤ)) :=
      mul_left_cancel₀ hF_mon.ne_zero hmul
    have hC : C (B + 1 + (k₁ : ℤ)) = C (B + 1 + (k₂ : ℤ)) := sub_right_inj.mp hX
    have hint : B + 1 + (k₁ : ℤ) = B + 1 + (k₂ : ℤ) := C_inj.mp hC
    omega
  · obtain ⟨hα, hT, hunit⟩ := hf_spec k
    have hdeg_R := (hB (B + 1 + k) (by omega)).1
    have hdeg_min : (minpoly ℤ (f k)).natDegree = 2 * t := by
      rw [← hdeg_R]
      exact (hα.spec_of_salemTracePoly_eq hT).2.2.1
    exact ⟨hα, hdeg_min, hunit⟩

/-- Infinitude of Salem numbers `α` of degree `2 * t` with `IsAlgebraicUnit (α ^ n - 1)` arising
from the odd-exponent trace-polynomial construction. -/
theorem infinite_salem_of_traceConstruction_odd {n t : ℕ} (hn1 : 1 ≤ n) (hn_odd : Odd n)
    (ht : (n + 3) / 2 ≤ t) {D : ℤ[X]} (hD_mon : D.Monic)
    (hD_sep : (D.map (Int.castRingHom ℚ)).Separable) (hD_deg : D.natDegree = t - (n + 3) / 2)
    (hD_roots : ∀ z : ℂ, aeval z D = 0 → z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2)
    (hD_cop : IsCoprime (D.map (Int.castRingHom ℚ))
      ((cyclotomicTracePoly n).map (Int.castRingHom ℚ))) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α ^ n - 1)} := by
  have h2_mon : (X - 2 : ℤ[X]).Monic := by rw [← C_ofNat]; exact monic_X_sub_C (2 : ℤ)
  have hF_mon : (cyclotomicTracePoly n * (X - 2) * D).Monic :=
    ((monic_cyclotomicTracePoly hn1).mul h2_mon).mul hD_mon
  exact infinite_of_traceConstruction hF_mon (by
    simpa only [traceConstructionOdd_def] using
      salem_trace_construction_odd hn1 hn_odd ht hD_mon hD_sep hD_deg hD_roots hD_cop)

/-- Infinitude of Salem numbers `α` of degree `2 * t` with `IsAlgebraicUnit (α ^ n - 1)` arising
from the even-exponent trace-polynomial construction. -/
theorem infinite_salem_of_traceConstruction_even {n t : ℕ} (hn1 : 1 ≤ n) (hn_even : Even n)
    (ht_odd : Odd t) (ht : (n + 4) / 2 ≤ t) {D : ℤ[X]} (hD_mon : D.Monic)
    (hD_sep : (D.map (Int.castRingHom ℚ)).Separable) (hD_deg : D.natDegree = t - (n + 4) / 2)
    (hD_roots : ∀ z : ℂ, aeval z D = 0 → z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2)
    (hD_cop : IsCoprime (D.map (Int.castRingHom ℚ))
      ((cyclotomicTracePoly n).map (Int.castRingHom ℚ))) :
    Set.Infinite {α : ℝ | α.IsSalem ∧ (minpoly ℤ α).natDegree = 2 * t ∧
      IsAlgebraicUnit (α ^ n - 1)} := by
  have h4_mon : (X ^ 2 - 4 : ℤ[X]).Monic := by
    rw [← C_ofNat]; exact monic_X_pow_sub_C (4 : ℤ) two_ne_zero
  have hF_mon : (cyclotomicTracePoly n * (X ^ 2 - 4) * D).Monic :=
    ((monic_cyclotomicTracePoly hn1).mul h4_mon).mul hD_mon
  exact infinite_of_traceConstruction hF_mon (by
    simpa only [traceConstructionEven_def] using
      salem_trace_construction_even hn1 hn_even ht_odd ht hD_mon hD_sep hD_deg hD_roots hD_cop)

/-- Joint non-vacuity witness for `Real.salem_trace_construction_odd` at `(n = 1, t = 2, D = 1)`:
all hypotheses are jointly inhabited and yield quartic Salem numbers `α` with
`IsAlgebraicUnit (α ^ 1 - 1)`. -/
theorem salem_trace_construction_odd_nonvacuous_witness :
    ∃ B : ℤ, ∀ a : ℤ, B < a →
      (Polynomial.traceConstructionOdd 1 1 a).natDegree = 2 ∧
      ∃ α : ℝ, α.IsSalem ∧ salemTracePoly α = Polynomial.traceConstructionOdd 1 1 a ∧
        IsAlgebraicUnit (α ^ 1 - 1) := by
  refine salem_trace_construction_odd (n := 1) (t := 2) (D := 1) le_rfl odd_one le_rfl
    monic_one ?_ (by simp) (fun z hz ↦ by simp at hz) ?_
  · simp [separable_one]
  · simp [isCoprime_one_left]

/-- Joint non-vacuity witness for `Real.salem_trace_construction_even` at `(n = 2, t = 3, D = 1)`:
all hypotheses are jointly inhabited and yield degree-six Salem numbers `α` with
`IsAlgebraicUnit (α ^ 2 - 1)`. -/
theorem salem_trace_construction_even_nonvacuous_witness :
    ∃ B : ℤ, ∀ a : ℤ, B < a →
      (Polynomial.traceConstructionEven 2 1 a).natDegree = 3 ∧
      ∃ α : ℝ, α.IsSalem ∧ salemTracePoly α = Polynomial.traceConstructionEven 2 1 a ∧
        IsAlgebraicUnit (α ^ 2 - 1) := by
  refine salem_trace_construction_even (n := 2) (t := 3) (D := 1) (by decide) even_two
    (by decide) le_rfl monic_one ?_ (by simp) (fun z hz ↦ by simp at hz) ?_
  · simp [separable_one]
  · simp [isCoprime_one_left]

end OddAndEvenConstructions

end Real

end Papers.arxiv_2309_07723
