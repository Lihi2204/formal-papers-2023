module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwon Choi, Jooyeon Park, "The minimal
   spectral radius with given independence number", arXiv:2304.06290,
   https://arxiv.org/abs/2304.06290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06290.BicyclicHyperbolic

import PaperLib.Combinatorics.SpectralGraph.Hofmeister
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Convexity, Theta/Coalesced Perron Equations, and Dumbbell Vertex-Splitting Step

This module establishes the hyperbolic convexity and Perron-equation foundations together with
the theta-versus-dumbbell comparisons and the vertex-splitting step inequality for bicyclic graphs
in Section 3 of Jinwon Choi and Jooyeon Park, *The minimal spectral radius with given independence
number* (`arXiv:2304.06290`):

1. **Hyperbolic identity and strict convexity**:
   `pathDiffSol_one_one_eq_cosh_sub_sinh_mul_tanh`, `pathDiffSol_one_one_strictConvex`.
2. **Perron equations and sub-eigenvector criteria for `P(m, p, q)` and `C(m, q)`**:
   `two_lt_adjSpectralRadius_thetaBicyclic`, `thetaBicyclic_branch_eq`,
   `thetaBicyclic_adjSpectralRadius_lt_of_sum_lt`, `coalescedCycles_branch_eq`,
   `coalescedCycles_adjSpectralRadius_lt_of_sum_lt`.
3. **Theta-versus-dumbbell spectral-radius comparison**:
   `adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic` and
   `adjSpectralRadius_thetaBicyclic_lt_dumbbellBicyclic_of_ne`.
4. **Dumbbell vertex-splitting step**:
   `adjSpectralRadius_dumbbellBicyclic_step_le`.

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`, Section 3).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2304_06290

open SimpleGraph

/-! ### 1. Hyperbolic Identity and Strict Convexity -/

section HyperbolicConvexity

private lemma cosh_lt_cosh_of_nonneg_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.cosh a < Real.cosh b := by
  have h1 : Real.cosh b = Real.cosh ((b + a) / 2 + (b - a) / 2) := by congr 1; ring
  have h2 : Real.cosh a = Real.cosh ((b + a) / 2 - (b - a) / 2) := by congr 1; ring
  rw [h1, h2, Real.cosh_add, Real.cosh_sub]
  have hp1 : 0 < Real.sinh ((b + a) / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hp2 : 0 < Real.sinh ((b - a) / 2) := Real.sinh_pos_iff.mpr (by linarith)
  linarith [mul_pos hp1 hp2]

private lemma tanh_add_sub_eq (x h : ℝ) :
    Real.sinh (x + h) / Real.cosh (x + h) - Real.sinh x / Real.cosh x =
      Real.sinh h / (Real.cosh (x + h) * Real.cosh x) := by
  have hc1 : Real.cosh (x + h) ≠ 0 := (Real.cosh_pos _).ne'
  have hc2 : Real.cosh x ≠ 0 := (Real.cosh_pos _).ne'
  rw [div_sub_div _ _ hc1 hc2, Real.sinh_add, Real.cosh_add]
  congr 1
  linear_combination Real.sinh h * Real.cosh_sq_sub_sinh_sq x

/-- Expresses `pathDiffSol t n 1 1 1` in terms of `cosh t`, `sinh t`, and `tanh (n * (t / 2))`. -/
theorem pathDiffSol_one_one_eq_cosh_sub_sinh_mul_tanh {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    pathDiffSol t n 1 1 1 =
      Real.cosh t -
        Real.sinh t * (Real.sinh ((n : ℝ) * (t / 2)) / Real.cosh ((n : ℝ) * (t / 2))) := by
  rw [pathDiffSol_def]
  simp only [Nat.cast_one, one_mul]
  let u : ℝ := (n : ℝ) * (t / 2)
  have hnum :
      Real.sinh t + Real.sinh (((n : ℝ) - 1) * t) =
        2 * Real.sinh u * Real.cosh (u - t) := by
    have h1 : Real.sinh t = Real.sinh (u - (u - t)) := by congr 1; ring
    have h2 : Real.sinh (((n : ℝ) - 1) * t) = Real.sinh (u + (u - t)) := by
      congr 1; dsimp only [u]; ring
    rw [h1, h2, Real.sinh_sub, Real.sinh_add]
    ring
  have hden : Real.sinh ((n : ℝ) * t) = 2 * Real.sinh u * Real.cosh u := by
    have h2 : (n : ℝ) * t = 2 * u := by dsimp only [u]; ring
    rw [h2, Real.sinh_two_mul]
  have hsh_ne : Real.sinh u ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hn) (half_pos ht))).ne'
  have hch_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [hnum, hden]
  have hcancel :
      (2 * Real.sinh u * Real.cosh (u - t)) / (2 * Real.sinh u * Real.cosh u) =
        Real.cosh (u - t) / Real.cosh u := by
    field_simp [hsh_ne, hch_ne]
  rw [hcancel, Real.cosh_sub]
  change (Real.cosh u * Real.cosh t - Real.sinh u * Real.sinh t) / Real.cosh u =
    Real.cosh t - Real.sinh t * (Real.sinh u / Real.cosh u)
  field_simp [hch_ne]

/-- Strict discrete convexity of `n ↦ pathDiffSol t n 1 1 1` for `t > 0`:
if `1 ≤ m` and `m + 2 ≤ p`, then
`f₁(t, m + 1, 1, 1) + f₁(t, p - 1, 1, 1) < f₁(t, m, 1, 1) + f₁(t, p, 1, 1)`. -/
theorem pathDiffSol_one_one_strictConvex {t : ℝ} (ht : 0 < t) {m p : ℕ} (hm : 1 ≤ m)
    (hmp : m + 2 ≤ p) :
    pathDiffSol t (m + 1) 1 1 1 + pathDiffSol t (p - 1) 1 1 1 <
      pathDiffSol t m 1 1 1 + pathDiffSol t p 1 1 1 := by
  rw [pathDiffSol_one_one_eq_cosh_sub_sinh_mul_tanh ht (by omega : 1 ≤ m + 1),
    pathDiffSol_one_one_eq_cosh_sub_sinh_mul_tanh ht (by omega : 1 ≤ p - 1),
    pathDiffSol_one_one_eq_cosh_sub_sinh_mul_tanh ht hm,
    pathDiffSol_one_one_eq_cosh_sub_sinh_mul_tanh ht (by omega : 1 ≤ p)]
  let h : ℝ := t / 2
  have hh : 0 < h := half_pos ht
  have hsh_h : 0 < Real.sinh h := Real.sinh_pos_iff.mpr hh
  have hsh_t : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  let x₁ : ℝ := (m : ℝ) * h
  let x₂ : ℝ := ((p - 1 : ℕ) : ℝ) * h
  have hx1_add : ((m + 1 : ℕ) : ℝ) * (t / 2) = x₁ + h := by
    dsimp only [x₁, h]; push_cast; ring
  have hx2_add : (p : ℝ) * (t / 2) = x₂ + h := by
    dsimp only [x₂, h]; rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
  have hx1_nn : 0 ≤ x₁ := mul_nonneg (Nat.cast_nonneg m) hh.le
  have hx1_lt_x2 : x₁ < x₂ := by
    have hlt : (m : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m < p - 1)
    exact mul_lt_mul_of_pos_right hlt hh
  have hc1 : Real.cosh x₁ < Real.cosh x₂ := cosh_lt_cosh_of_nonneg_of_lt hx1_nn hx1_lt_x2
  have hc2 : Real.cosh (x₁ + h) < Real.cosh (x₂ + h) :=
    cosh_lt_cosh_of_nonneg_of_lt (by linarith) (by linarith)
  have hprod :
      Real.cosh (x₁ + h) * Real.cosh x₁ < Real.cosh (x₂ + h) * Real.cosh x₂ :=
    mul_lt_mul'' hc2 hc1 (Real.cosh_pos _).le (Real.cosh_pos _).le
  have hdiv_lt :
      Real.sinh h / (Real.cosh (x₂ + h) * Real.cosh x₂) <
        Real.sinh h / (Real.cosh (x₁ + h) * Real.cosh x₁) :=
    div_lt_div_of_pos_left hsh_h (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)) hprod
  have htd1 := tanh_add_sub_eq x₁ h
  have htd2 := tanh_add_sub_eq x₂ h
  have hth_gt :
      Real.sinh x₁ / Real.cosh x₁ + Real.sinh (x₂ + h) / Real.cosh (x₂ + h) <
        Real.sinh (x₁ + h) / Real.cosh (x₁ + h) + Real.sinh x₂ / Real.cosh x₂ := by
    linarith
  rw [hx1_add, hx2_add]
  change Real.cosh t - Real.sinh t * (Real.sinh (x₁ + h) / Real.cosh (x₁ + h)) +
      (Real.cosh t - Real.sinh t * (Real.sinh x₂ / Real.cosh x₂)) <
    Real.cosh t - Real.sinh t * (Real.sinh x₁ / Real.cosh x₁) +
      (Real.cosh t - Real.sinh t * (Real.sinh (x₂ + h) / Real.cosh (x₂ + h)))
  nlinarith

end HyperbolicConvexity

/-! ### 2. Theta and Coalesced-Cycle Perron Equations -/

section ThetaAndCoalescedPerron

private lemma pathDiffSol_symm_one (t : ℝ) {k i : ℕ} (hik : i ≤ k) :
    pathDiffSol t k i 1 1 = pathDiffSol t k (k - i) 1 1 := by
  rw [pathDiffSol_def, pathDiffSol_def, Nat.cast_sub hik]
  have hsub : (k : ℝ) - ((k : ℝ) - (i : ℝ)) = (i : ℝ) := by ring
  rw [hsub]; congr 1; ring

private lemma pathDiffSol_scale_eq (t : ℝ) (k i : ℕ) (c : ℝ) :
    pathDiffSol t k i c c = c * pathDiffSol t k i 1 1 := by
  rw [pathDiffSol_def, pathDiffSol_def]; ring

private lemma pathDiffSol_pos_of_pos_of_lt {t : ℝ} (ht : 0 < t) {k i : ℕ} (hi0 : 0 < i)
    (hik : i < k) :
    0 < pathDiffSol t k i 1 1 := by
  rw [pathDiffSol_def]
  have h1 : 0 < Real.sinh ((i : ℝ) * t) :=
    Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hi0) ht)
  have h2 : 0 < Real.sinh (((k : ℝ) - (i : ℝ)) * t) :=
    Real.sinh_pos_iff.mpr (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hik)) ht)
  have h3 : 0 < Real.sinh ((k : ℝ) * t) :=
    Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) ht)
  exact div_pos (by linarith) h3

/-- Every valid theta bicyclic graph `P(m, p, q)` satisfies `2 < ρ(P(m, p, q))`. -/
theorem two_lt_adjSpectralRadius_thetaBicyclic {m p q : ℕ} (h : IsValidThetaParams m p q) :
    2 < (thetaBicyclic m p q).adjSpectralRadius := by
  have hle := sum_sq_degree_le_card_mul_adjSpectralRadius_sq (thetaBicyclic m p q)
  have hsum :
      ∑ v : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1),
          ((thetaBicyclic m p q).degree v : ℝ) ^ 2 =
        4 * (Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) : ℝ) + 10 := by
    rw [Fintype.sum_sum_type, Fintype.card_sum]
    simp only [degree_thetaBicyclic_inl h, degree_thetaBicyclic_inr h, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hcard : (0 : ℝ) < Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hnn : 0 ≤ (thetaBicyclic m p q).adjSpectralRadius := adjSpectralRadius_nonneg _
  by_contra hle2
  push Not at hle2
  have hsq : (thetaBicyclic m p q).adjSpectralRadius ^ 2 ≤ 4 := by nlinarith
  nlinarith

private lemma sum_neighborFinset_thetaBicyclic_inr {m p q : ℕ} (h : IsValidThetaParams m p q)
    (e : Fin 3) {r : ℕ} (hr : r + 1 < ![m, p, q] e)
    (f : (Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1)) → ℝ) :
    let hValid := isSimpleSubdivision_theta_iff.mpr h
    let w := chainWalk hValid e
    ∑ u ∈ (thetaBicyclic m p q).neighborFinset (Sum.inr ⟨e, ⟨r, by omega⟩⟩), f u =
      f (w.getVert r) + f (w.getVert (r + 2)) := by
  intro hValid w
  have hlen : w.length = ![m, p, q] e := chainWalk_length hValid e
  have hget : w.getVert (r + 1) = Sum.inr ⟨e, ⟨r, by omega⟩⟩ := by
    simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) hr
  have hdeg2 : (thetaBicyclic m p q).degree (Sum.inr ⟨e, ⟨r, by omega⟩⟩) = 2 :=
    degree_thetaBicyclic_inr h e ⟨r, by omega⟩
  have hadj_prev : (thetaBicyclic m p q).Adj (w.getVert r) (w.getVert (r + 1)) :=
    w.adj_getVert_succ (by omega)
  have hadj_next : (thetaBicyclic m p q).Adj (w.getVert (r + 1)) (w.getVert (r + 2)) :=
    w.adj_getVert_succ (by omega)
  have hne_pn : w.getVert r ≠ w.getVert (r + 2) := by
    intro heq
    rcases eq_or_ne r 0 with rfl | hr_pos
    · have h0 : w.getVert 0 = Sum.inl 0 := Walk.getVert_zero w
      by_cases h2lt : 2 < ![m, p, q] e
      · have h2 : w.getVert 2 = Sum.inr ⟨e, ⟨1, by omega⟩⟩ := by
          simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) h2lt
        rw [h0, h2] at heq; cases heq
      · have h2v : w.getVert (0 + 2) = Sum.inl 1 := by
          have h2eq : w.getVert (0 + 2) = w.getVert w.length := congrArg w.getVert (by omega)
          rw [h2eq, Walk.getVert_length]
        rw [h0, h2v] at heq; simp at heq
    · by_cases hr2k : r + 2 < ![m, p, q] e
      · have h_r : w.getVert r = Sum.inr ⟨e, ⟨r - 1, by omega⟩⟩ := by
          simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) (by omega)
        have h_r2 : w.getVert (r + 2) = Sum.inr ⟨e, ⟨r + 1, by omega⟩⟩ := by
          simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) hr2k
        rw [h_r, h_r2] at heq
        have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).2)
        dsimp only at this; omega
      · have hr2_eq : r + 2 = w.length := by omega
        have h_r : w.getVert r = Sum.inr ⟨e, ⟨r - 1, by omega⟩⟩ := by
          simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) (by omega)
        rw [h_r, hr2_eq, Walk.getVert_length] at heq; cases heq
  have hnbr : (thetaBicyclic m p q).neighborFinset (Sum.inr ⟨e, ⟨r, by omega⟩⟩) =
      {w.getVert r, w.getVert (r + 2)} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl
      · rw [← hget]; exact hadj_prev.symm
      · rw [← hget]; exact hadj_next
    · rw [card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hne_pn]
  rw [hnbr, Finset.sum_pair hne_pn]

private def thetaNbrZero {m p q : ℕ} (h : IsValidThetaParams m p q) (e : Fin 3) :
    Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1) :=
  if h1 : ![m, p, q] e = 1 then Sum.inl 1
  else Sum.inr ⟨e, ⟨0,
    by have := (isSimpleSubdivision_iff.mp (isSimpleSubdivision_theta_iff.mpr h)).1 e; omega⟩⟩

private def thetaNbrOne {m p q : ℕ} (h : IsValidThetaParams m p q) (e : Fin 3) :
    Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1) :=
  if h1 : ![m, p, q] e = 1 then Sum.inl 0
  else Sum.inr ⟨e, ⟨![m, p, q] e - 2,
    by have := (isSimpleSubdivision_iff.mp (isSimpleSubdivision_theta_iff.mpr h)).1 e; omega⟩⟩

private lemma sum_neighborFinset_thetaBicyclic_inl_zero {m p q : ℕ} (h : IsValidThetaParams m p q)
    (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) → ℝ) :
    ∑ u ∈ (thetaBicyclic m p q).neighborFinset (Sum.inl 0), f u =
      f (thetaNbrZero h 0) + f (thetaNbrZero h 1) + f (thetaNbrZero h 2) := by
  have h1s := isValidThetaParams_iff.mp h
  have hv_inj : Function.Injective (thetaNbrZero h) := by
    intro e₁ e₂ heq
    by_contra hne
    dsimp only [thetaNbrZero] at heq
    by_cases h1 : ![m, p, q] e₁ = 1 <;> by_cases h2 : ![m, p, q] e₂ = 1
    · fin_cases e₁ <;> fin_cases e₂ <;> simp_all
    · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
    · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact hne (congrArg Sigma.fst (Sum.inr.inj heq))
  have h01 : thetaNbrZero h 0 ≠ thetaNbrZero h 1 := fun h0 ↦ absurd (hv_inj h0) (by decide)
  have h02 : thetaNbrZero h 0 ≠ thetaNbrZero h 2 := fun h0 ↦ absurd (hv_inj h0) (by decide)
  have h12 : thetaNbrZero h 1 ≠ thetaNbrZero h 2 := fun h0 ↦ absurd (hv_inj h0) (by decide)
  have hnm1 : thetaNbrZero h 0 ∉ ({thetaNbrZero h 1, thetaNbrZero h 2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
  have hnm2 : thetaNbrZero h 1 ∉ ({thetaNbrZero h 2} : Finset _) := by
    simp only [Finset.mem_singleton]; exact h12
  have hv_adj : ∀ e : Fin 3, (thetaBicyclic m p q).Adj (Sum.inl 0) (thetaNbrZero h e) := by
    intro e; dsimp only [thetaNbrZero]; split_ifs with h1
    · rw [thetaBicyclic_adj_inl_inl]; exact ⟨by decide, e, h1, rfl⟩
    · rw [thetaBicyclic_adj_inl_inr]; exact Or.inl ⟨rfl, rfl⟩
  have hnbr : (thetaBicyclic m p q).neighborFinset (Sum.inl 0) =
      {thetaNbrZero h 0, thetaNbrZero h 1, thetaNbrZero h 2} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · exact hv_adj 0
      · exact hv_adj 1
      · exact hv_adj 2
    · rw [card_neighborFinset_eq_degree, degree_thetaBicyclic_inl_zero h,
        Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2,
        Finset.card_singleton]
  rw [hnbr, Finset.sum_insert hnm1, Finset.sum_insert hnm2, Finset.sum_singleton]
  ring

private lemma sum_neighborFinset_thetaBicyclic_inl_one {m p q : ℕ} (h : IsValidThetaParams m p q)
    (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) → ℝ) :
    ∑ u ∈ (thetaBicyclic m p q).neighborFinset (Sum.inl 1), f u =
      f (thetaNbrOne h 0) + f (thetaNbrOne h 1) + f (thetaNbrOne h 2) := by
  have h1s := isValidThetaParams_iff.mp h
  have hv_inj : Function.Injective (thetaNbrOne h) := by
    intro e₁ e₂ heq
    by_contra hne
    dsimp only [thetaNbrOne] at heq
    by_cases h1 : ![m, p, q] e₁ = 1 <;> by_cases h2 : ![m, p, q] e₂ = 1
    · fin_cases e₁ <;> fin_cases e₂ <;> simp_all
    · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
    · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact hne (congrArg Sigma.fst (Sum.inr.inj heq))
  have h01 : thetaNbrOne h 0 ≠ thetaNbrOne h 1 := fun h0 ↦ absurd (hv_inj h0) (by decide)
  have h02 : thetaNbrOne h 0 ≠ thetaNbrOne h 2 := fun h0 ↦ absurd (hv_inj h0) (by decide)
  have h12 : thetaNbrOne h 1 ≠ thetaNbrOne h 2 := fun h0 ↦ absurd (hv_inj h0) (by decide)
  have hnm1 : thetaNbrOne h 0 ∉ ({thetaNbrOne h 1, thetaNbrOne h 2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
  have hnm2 : thetaNbrOne h 1 ∉ ({thetaNbrOne h 2} : Finset _) := by
    simp only [Finset.mem_singleton]; exact h12
  have hv_adj : ∀ e : Fin 3, (thetaBicyclic m p q).Adj (Sum.inl 1) (thetaNbrOne h e) := by
    intro e; dsimp only [thetaNbrOne]; split_ifs with h1
    · rw [thetaBicyclic_adj_inl_inl]; exact ⟨by decide, e, h1, by decide⟩
    · rw [thetaBicyclic_adj_inl_inr]
      have hge := (isSimpleSubdivision_iff.mp (isSimpleSubdivision_theta_iff.mpr h)).1 e
      exact Or.inr ⟨rfl, by dsimp only; omega⟩
  have hnbr : (thetaBicyclic m p q).neighborFinset (Sum.inl 1) =
      {thetaNbrOne h 0, thetaNbrOne h 1, thetaNbrOne h 2} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · exact hv_adj 0
      · exact hv_adj 1
      · exact hv_adj 2
    · rw [card_neighborFinset_eq_degree, degree_thetaBicyclic_inl_one h,
        Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2,
        Finset.card_singleton]
  rw [hnbr, Finset.sum_insert hnm1, Finset.sum_insert hnm2, Finset.sum_singleton]
  ring

private def thetaFlipIso (m p q : ℕ) : thetaBicyclic m p q ≃g thetaBicyclic m p q :=
  chainGraphReindexIso (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin 3)) (fun _ ↦ true)
    (fun _ ↦ rfl) (fun _ ↦ by decide) (fun _ ↦ by decide)

private lemma thetaBicyclic_perronVec_inl_eq {m p q : ℕ} (h : IsValidThetaParams m p q) :
    perronVec (connected_thetaBicyclic h) (Sum.inl 0) =
      perronVec (connected_thetaBicyclic h) (Sum.inl 1) := by
  let hConn := connected_thetaBicyclic h
  let x := perronVec hConn
  let φ := thetaFlipIso m p q
  let y := x ∘ φ
  have hy_pos : ∀ v, 0 < y v := fun v ↦ perronVec_pos hConn (φ v)
  have hy_dot : y ⬝ᵥ y = 1 := by
    have hdot := perronVec_dotProduct_self hConn
    change ∑ i, x (φ.toEquiv i) * x (φ.toEquiv i) = 1
    exact (Equiv.sum_comp φ.toEquiv (fun v ↦ x v * x v)).trans hdot
  have hy_eig : (thetaBicyclic m p q).adjMatrix ℝ *ᵥ y =
      (thetaBicyclic m p q).adjSpectralRadius • y := by
    ext v
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hsum :
        ∑ u ∈ (thetaBicyclic m p q).neighborFinset v, x (φ u) =
          ∑ w ∈ (thetaBicyclic m p q).neighborFinset (φ v), x w := by
      refine Finset.sum_bij (fun u _ ↦ φ u) (fun u hu ↦ ?_) (fun _ _ _ _ h0 ↦ φ.injective h0)
        (fun w hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩) (fun _ _ ↦ rfl)
      · exact (mem_neighborFinset ..).mpr (φ.map_rel_iff.mpr ((mem_neighborFinset ..).mp hu))
      · refine (mem_neighborFinset ..).mpr ?_
        rw [← φ.map_rel_iff, φ.apply_symm_apply]
        exact (mem_neighborFinset ..).mp hw
    simpa only [y, Function.comp_apply] using hsum.trans (adjMatrix_mulVec_perronVec_apply hConn _)
  have hyx : y = x :=
    (existsUnique_perronVec hConn).unique ⟨hy_pos, hy_dot, hy_eig⟩
      ⟨perronVec_pos hConn, perronVec_dotProduct_self hConn, adjMatrix_mulVec_perronVec hConn⟩
  have h0 := congrFun hyx (Sum.inl 0)
  have hφ0 : φ (Sum.inl 0) = Sum.inl 1 := rfl
  simpa only [y, Function.comp_apply, hφ0] using h0.symm

/-- Perron branch equation for a valid theta graph `P(m, p, q)`:
if `2 * cosh t = ρ(P(m, p, q))` with `t > 0`, then
`2 * cosh t = f₁(t, m, 1, 1) + f₁(t, p, 1, 1) + f₁(t, q, 1, 1)`. -/
theorem thetaBicyclic_branch_eq {m p q : ℕ} (h : IsValidThetaParams m p q) {t : ℝ} (ht : 0 < t)
    (ht_eq : 2 * Real.cosh t = (thetaBicyclic m p q).adjSpectralRadius) :
    2 * Real.cosh t =
      pathDiffSol t m 1 1 1 + pathDiffSol t p 1 1 1 + pathDiffSol t q 1 1 1 := by
  let hConn := connected_thetaBicyclic h
  let x := perronVec hConn
  let a := x (Sum.inl 0)
  have ha_pos : 0 < a := perronVec_pos hConn (Sum.inl 0)
  have hab : x (Sum.inl 1) = a := (thetaBicyclic_perronVec_inl_eq h).symm
  let hValid := isSimpleSubdivision_theta_iff.mpr h
  have hchain : ∀ (e : Fin 3) (i : Fin (![m, p, q] e - 1)),
      x (Sum.inr ⟨e, i⟩) = a * pathDiffSol t (![m, p, q] e) (i.1 + 1) 1 1 := by
    intro e i
    let w := chainWalk hValid e
    have hlen : w.length = ![m, p, q] e := chainWalk_length hValid e
    let seq : ℕ → ℝ := fun r ↦ if r ≤ ![m, p, q] e then x (w.getVert r) else 0
    have hseq0 : seq 0 = a := by
      simp only [seq, Nat.zero_le, ↓reduceIte, Walk.getVert_zero]; rfl
    have hseqk : seq (![m, p, q] e) = a := by
      simp only [seq, le_rfl, ↓reduceIte]
      have hlast : w.getVert (![m, p, q] e) = Sum.inl 1 := by rw [← hlen, Walk.getVert_length]
      rw [hlast]; exact hab
    have hseq_rec : ∀ r : ℕ, r + 1 < ![m, p, q] e →
        (2 * Real.cosh t) * seq (r + 1) = seq r + seq (r + 2) := by
      intro r hr
      have hget : w.getVert (r + 1) = Sum.inr ⟨e, ⟨r, by omega⟩⟩ := by
        simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) hr
      have heig := adjMatrix_mulVec_perronVec_apply hConn (Sum.inr ⟨e, ⟨r, by omega⟩⟩)
      rw [sum_neighborFinset_thetaBicyclic_inr h e hr, ← ht_eq, ← hget] at heig
      simp only [seq, show r ≤ ![m, p, q] e by omega, show r + 1 ≤ ![m, p, q] e by omega,
        show r + 2 ≤ ![m, p, q] e by omega, ↓reduceIte]
      linarith
    have hlen_pos : 1 ≤ ![m, p, q] e := (isSimpleSubdivision_iff.mp hValid).1 e
    have hi_lt : i.1 + 1 < ![m, p, q] e := by have := i.2; omega
    have hsol := eq_pathDiffSol_of_recurrence ht hlen_pos hseq0 hseqk hseq_rec
      (i.1 + 1) (by omega)
    have hget_i : seq (i.1 + 1) = x (Sum.inr ⟨e, i⟩) := by
      simp only [seq, show i.1 + 1 ≤ ![m, p, q] e by omega, ↓reduceIte]
      have h1 := chainWalk_getVert_of_pos_of_lt hValid e (k := i.1 + 1) (by omega) hi_lt
      simpa using congrArg x h1
    rw [← hget_i, hsol, pathDiffSol_scale_eq]
  have heig0 := adjMatrix_mulVec_perronVec_apply hConn (Sum.inl 0)
  rw [sum_neighborFinset_thetaBicyclic_inl_zero h, ← ht_eq] at heig0
  have hval : ∀ e : Fin 3,
      perronVec hConn (thetaNbrZero h e) = a * pathDiffSol t (![m, p, q] e) 1 1 1 := by
    intro e; dsimp only [thetaNbrZero]; split_ifs with h1
    · rw [show perronVec hConn (Sum.inl 1) = a from hab, h1, pathDiffSol_self ht le_rfl 1 1,
        mul_one]
    · exact hchain e ⟨0, by have := (isSimpleSubdivision_iff.mp hValid).1 e; omega⟩
  rw [hval 0, hval 1, hval 2] at heig0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heig0
  exact mul_left_cancel₀ ha_pos.ne' (by linarith)

private noncomputable def thetaTestVec (t : ℝ) (m p q : ℕ) :
    (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) → ℝ
  | Sum.inl _ => 1
  | Sum.inr ⟨e, i⟩ => pathDiffSol t (![m, p, q] e) (i.1 + 1) 1 1

private lemma thetaBicyclic_adjMatrix_mulVec_pathDiffSol {m p q : ℕ} (h : IsValidThetaParams m p q)
    {t : ℝ} (ht : 0 < t) :
    (∀ z, 0 < thetaTestVec t m p q z) ∧
    (∀ b : Fin 2, ((thetaBicyclic m p q).adjMatrix ℝ *ᵥ thetaTestVec t m p q) (Sum.inl b) =
      pathDiffSol t m 1 1 1 + pathDiffSol t p 1 1 1 + pathDiffSol t q 1 1 1) ∧
    (∀ (e : Fin 3) (i : Fin (![m, p, q] e - 1)),
      ((thetaBicyclic m p q).adjMatrix ℝ *ᵥ thetaTestVec t m p q) (Sum.inr ⟨e, i⟩) =
        (2 * Real.cosh t) * thetaTestVec t m p q (Sum.inr ⟨e, i⟩)) := by
  let hValid := isSimpleSubdivision_theta_iff.mpr h
  refine ⟨?_, ?_, ?_⟩
  · rintro (b | ⟨e, i⟩)
    · exact zero_lt_one
    · exact pathDiffSol_pos_of_pos_of_lt ht (by omega) (by have := i.2; omega)
  · intro b; fin_cases b
    · change ((thetaBicyclic m p q).adjMatrix ℝ *ᵥ thetaTestVec t m p q) (Sum.inl 0) = _
      rw [adjMatrix_mulVec_apply, sum_neighborFinset_thetaBicyclic_inl_zero h]
      have hval : ∀ e : Fin 3,
          thetaTestVec t m p q (thetaNbrZero h e) = pathDiffSol t (![m, p, q] e) 1 1 1 := by
        intro e; dsimp only [thetaNbrZero]; split_ifs with h1
        · rw [h1, pathDiffSol_self ht le_rfl 1 1]; rfl
        · rfl
      rw [hval 0, hval 1, hval 2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · change ((thetaBicyclic m p q).adjMatrix ℝ *ᵥ thetaTestVec t m p q) (Sum.inl 1) = _
      rw [adjMatrix_mulVec_apply, sum_neighborFinset_thetaBicyclic_inl_one h]
      have hval : ∀ e : Fin 3,
          thetaTestVec t m p q (thetaNbrOne h e) = pathDiffSol t (![m, p, q] e) 1 1 1 := by
        intro e; dsimp only [thetaNbrOne]; split_ifs with h1
        · rw [h1, pathDiffSol_self ht le_rfl 1 1]; rfl
        · have hge := (isSimpleSubdivision_iff.mp hValid).1 e
          dsimp only [thetaTestVec]
          rw [pathDiffSol_symm_one t (by omega)]
          congr 1; omega
      rw [hval 0, hval 1, hval 2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · intro e i
    let w := chainWalk hValid e
    have hlen : w.length = ![m, p, q] e := chainWalk_length hValid e
    have hlen_pos : 1 ≤ ![m, p, q] e := (isSimpleSubdivision_iff.mp hValid).1 e
    have hi_lt : i.1 + 1 < ![m, p, q] e := by have := i.2; omega
    have hy_get : ∀ r : ℕ, r ≤ ![m, p, q] e →
        thetaTestVec t m p q (w.getVert r) = pathDiffSol t (![m, p, q] e) r 1 1 := by
      intro r hr
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [Walk.getVert_zero]; exact (pathDiffSol_zero ht hlen_pos 1 1).symm
      · by_cases hrk : r = ![m, p, q] e
        · subst hrk
          have hrw : w.getVert (![m, p, q] e) = Sum.inl 1 := by rw [← hlen, Walk.getVert_length]
          rw [hrw]; exact (pathDiffSol_self ht hlen_pos 1 1).symm
        · have h1 := chainWalk_getVert_of_pos_of_lt hValid e (k := r) (by omega) (by omega)
          have h1' : w.getVert r = Sum.inr ⟨e, ⟨r - 1, by omega⟩⟩ := by simpa using h1
          rw [h1']; dsimp only [thetaTestVec]; congr 1; omega
    have hi_eq : (Sum.inr ⟨e, i⟩ : Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1)) =
        Sum.inr ⟨e, ⟨i.1, by omega⟩⟩ := rfl
    rw [adjMatrix_mulVec_apply, hi_eq, sum_neighborFinset_thetaBicyclic_inr h e hi_lt,
      hy_get i.1 (by omega), hy_get (i.1 + 2) (by omega)]
    dsimp only [thetaTestVec]
    exact (pathDiffSol_recurrence t (![m, p, q] e) i.1 1 1).symm

/-- Sub-eigenvector strict upper bound for `thetaBicyclic m p q`:
if `f₁(t, m, 1, 1) + f₁(t, p, 1, 1) + f₁(t, q, 1, 1) < 2 * cosh t`, then
`ρ(P(m, p, q)) < 2 * cosh t`. -/
theorem thetaBicyclic_adjSpectralRadius_lt_of_sum_lt {m p q : ℕ} (h : IsValidThetaParams m p q)
    {t : ℝ} (ht : 0 < t)
    (hlt : pathDiffSol t m 1 1 1 + pathDiffSol t p 1 1 1 + pathDiffSol t q 1 1 1 <
      2 * Real.cosh t) :
    (thetaBicyclic m p q).adjSpectralRadius < 2 * Real.cosh t := by
  obtain ⟨hy_pos, hrow_inl, hrow_inr⟩ := thetaBicyclic_adjMatrix_mulVec_pathDiffSol h ht
  have hy_ne : thetaTestVec t m p q ≠ 0 :=
    fun h0 ↦ (hy_pos (Sum.inl 0)).ne' (congrFun h0 (Sum.inl 0))
  have hle : ∀ z, ((thetaBicyclic m p q).adjMatrix ℝ *ᵥ thetaTestVec t m p q) z ≤
      (2 * Real.cosh t) * thetaTestVec t m p q z := by
    rintro (b | ⟨e, i⟩)
    · rw [hrow_inl b]; dsimp only [thetaTestVec]; linarith
    · rw [hrow_inr e i]
  have hlt0 :
      ((thetaBicyclic m p q).adjMatrix ℝ *ᵥ thetaTestVec t m p q) (Sum.inl 0) <
        (2 * Real.cosh t) * thetaTestVec t m p q (Sum.inl 0) := by
    rw [hrow_inl 0]; dsimp only [thetaTestVec]; linarith
  exact (perronFrobenius_subeig_lt (connected_thetaBicyclic h) (fun z ↦ (hy_pos z).le) hy_ne hle
    ⟨Sum.inl 0, hlt0⟩).2

private lemma sum_neighborFinset_coalescedCycles_inr {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q)
    (e : Fin 2) {r : ℕ} (hr : r + 1 < ![m, q] e)
    (f : (Fin 1 ⊕ Σ e' : Fin 2, Fin (![m, q] e' - 1)) → ℝ) :
    let hValid := isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩
    let w := chainWalk hValid e
    ∑ u ∈ (coalescedCycles m q).neighborFinset (Sum.inr ⟨e, ⟨r, by omega⟩⟩), f u =
      f (w.getVert r) + f (w.getVert (r + 2)) := by
  intro hValid w
  have hlen : w.length = ![m, q] e := chainWalk_length hValid e
  have hge3 : 3 ≤ ![m, q] e := by fin_cases e <;> simpa
  have hget : w.getVert (r + 1) = Sum.inr ⟨e, ⟨r, by omega⟩⟩ := by
    simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) hr
  have hdeg2 : (coalescedCycles m q).degree (Sum.inr ⟨e, ⟨r, by omega⟩⟩) = 2 :=
    degree_coalescedCycles_inr hm hq e ⟨r, by omega⟩
  have hadj_prev : (coalescedCycles m q).Adj (w.getVert r) (w.getVert (r + 1)) :=
    w.adj_getVert_succ (by omega)
  have hadj_next : (coalescedCycles m q).Adj (w.getVert (r + 1)) (w.getVert (r + 2)) :=
    w.adj_getVert_succ (by omega)
  have hne_pn : w.getVert r ≠ w.getVert (r + 2) := by
    intro heq
    rcases eq_or_ne r 0 with rfl | hr_pos
    · have h0 : w.getVert 0 = Sum.inl 0 := Walk.getVert_zero w
      have h2 : w.getVert 2 = Sum.inr ⟨e, ⟨1, by omega⟩⟩ := by
        simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) (by omega : 2 < ![m, q] e)
      rw [h0, h2] at heq; cases heq
    · by_cases hr2k : r + 2 < ![m, q] e
      · have h_r : w.getVert r = Sum.inr ⟨e, ⟨r - 1, by omega⟩⟩ := by
          simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) (by omega)
        have h_r2 : w.getVert (r + 2) = Sum.inr ⟨e, ⟨r + 1, by omega⟩⟩ := by
          simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) hr2k
        rw [h_r, h_r2] at heq
        have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).2)
        dsimp only at this; omega
      · have hr2_eq : r + 2 = w.length := by omega
        have h_r : w.getVert r = Sum.inr ⟨e, ⟨r - 1, by omega⟩⟩ := by
          simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) (by omega)
        rw [h_r, hr2_eq, Walk.getVert_length] at heq; cases heq
  have hnbr : (coalescedCycles m q).neighborFinset (Sum.inr ⟨e, ⟨r, by omega⟩⟩) =
      {w.getVert r, w.getVert (r + 2)} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl
      · rw [← hget]; exact hadj_prev.symm
      · rw [← hget]; exact hadj_next
    · rw [card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hne_pn]
  rw [hnbr, Finset.sum_pair hne_pn]

private lemma sum_neighborFinset_coalescedCycles_inl_zero {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q)
    (f : (Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1)) → ℝ) :
    ∑ u ∈ (coalescedCycles m q).neighborFinset (Sum.inl 0), f u =
      f (Sum.inr ⟨0, (⟨0, by omega⟩ : Fin (m - 1))⟩) +
      f (Sum.inr ⟨0, (⟨m - 2, by omega⟩ : Fin (m - 1))⟩) +
      f (Sum.inr ⟨1, (⟨0, by omega⟩ : Fin (q - 1))⟩) +
      f (Sum.inr ⟨1, (⟨q - 2, by omega⟩ : Fin (q - 1))⟩) := by
  let v₁ : Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1) := Sum.inr ⟨0, (⟨0, by omega⟩ : Fin (m - 1))⟩
  let v₂ : Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1) :=
    Sum.inr ⟨0, (⟨m - 2, by omega⟩ : Fin (m - 1))⟩
  let v₃ : Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1) := Sum.inr ⟨1, (⟨0, by omega⟩ : Fin (q - 1))⟩
  let v₄ : Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1) :=
    Sum.inr ⟨1, (⟨q - 2, by omega⟩ : Fin (q - 1))⟩
  have h12 : v₁ ≠ v₂ := by
    intro h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
    dsimp only at this; omega
  have h34 : v₃ ≠ v₄ := by
    intro h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
    dsimp only at this; omega
  have h13 : v₁ ≠ v₃ := by
    intro h; have hfst : (0 : Fin 2) = 1 := congrArg Sigma.fst (Sum.inr.inj h)
    exact absurd hfst (by decide)
  have h14 : v₁ ≠ v₄ := by
    intro h; have hfst : (0 : Fin 2) = 1 := congrArg Sigma.fst (Sum.inr.inj h)
    exact absurd hfst (by decide)
  have h23 : v₂ ≠ v₃ := by
    intro h; have hfst : (0 : Fin 2) = 1 := congrArg Sigma.fst (Sum.inr.inj h)
    exact absurd hfst (by decide)
  have h24 : v₂ ≠ v₄ := by
    intro h; have hfst : (0 : Fin 2) = 1 := congrArg Sigma.fst (Sum.inr.inj h)
    exact absurd hfst (by decide)
  have hnm1 : v₁ ∉ ({v₂, v₃, v₄} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13, h14⟩
  have hnm2 : v₂ ∉ ({v₃, v₄} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24⟩
  have hnm3 : v₃ ∉ ({v₄} : Finset _) := by
    simp only [Finset.mem_singleton]; exact h34
  have hnbr : (coalescedCycles m q).neighborFinset (Sum.inl 0) = {v₁, v₂, v₃, v₄} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl | rfl
      · simp [v₁]
      · rw [coalescedCycles_adj_inl_inr]; exact Or.inr ⟨rfl, by dsimp only [v₂]; simp; omega⟩
      · simp [v₃]
      · rw [coalescedCycles_adj_inl_inr]; exact Or.inr ⟨rfl, by dsimp only [v₄]; simp; omega⟩
    · rw [card_neighborFinset_eq_degree, degree_coalescedCycles_inl_zero hm hq,
        Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2,
        Finset.card_insert_of_notMem hnm3, Finset.card_singleton]
  rw [hnbr, Finset.sum_insert hnm1, Finset.sum_insert hnm2, Finset.sum_insert hnm3,
    Finset.sum_singleton]
  ring

/-- Perron branch equation for a coalesced-cycles graph `C(m, q)` (`3 ≤ m`, `3 ≤ q`):
if `2 * cosh t = ρ(C(m, q))` with `t > 0`, then
`2 * cosh t = 2 * f₁(t, m, 1, 1) + 2 * f₁(t, q, 1, 1)`. -/
theorem coalescedCycles_branch_eq {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) {t : ℝ} (ht : 0 < t)
    (ht_eq : 2 * Real.cosh t = (coalescedCycles m q).adjSpectralRadius) :
    2 * Real.cosh t = 2 * pathDiffSol t m 1 1 1 + 2 * pathDiffSol t q 1 1 1 := by
  let hConn := connected_coalescedCycles hm hq
  let x := perronVec hConn
  let a := x (Sum.inl 0)
  have ha_pos : 0 < a := perronVec_pos hConn (Sum.inl 0)
  let hValid := isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩
  have hchain : ∀ (e : Fin 2) (i : Fin (![m, q] e - 1)),
      x (Sum.inr ⟨e, i⟩) = a * pathDiffSol t (![m, q] e) (i.1 + 1) 1 1 := by
    intro e i
    let w := chainWalk hValid e
    have hlen : w.length = ![m, q] e := chainWalk_length hValid e
    let seq : ℕ → ℝ := fun r ↦ if r ≤ ![m, q] e then x (w.getVert r) else 0
    have hseq0 : seq 0 = a := by
      simp only [seq, Nat.zero_le, ↓reduceIte, Walk.getVert_zero]; rfl
    have hseqk : seq (![m, q] e) = a := by
      simp only [seq, le_rfl, ↓reduceIte]
      have hlast : w.getVert (![m, q] e) = Sum.inl 0 := by rw [← hlen, Walk.getVert_length]
      rw [hlast]
    have hseq_rec : ∀ r : ℕ, r + 1 < ![m, q] e →
        (2 * Real.cosh t) * seq (r + 1) = seq r + seq (r + 2) := by
      intro r hr
      have hget : w.getVert (r + 1) = Sum.inr ⟨e, ⟨r, by omega⟩⟩ := by
        simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) hr
      have heig := adjMatrix_mulVec_perronVec_apply hConn (Sum.inr ⟨e, ⟨r, by omega⟩⟩)
      rw [sum_neighborFinset_coalescedCycles_inr hm hq e hr, ← ht_eq, ← hget] at heig
      simp only [seq, show r ≤ ![m, q] e by omega, show r + 1 ≤ ![m, q] e by omega,
        show r + 2 ≤ ![m, q] e by omega, ↓reduceIte]
      linarith
    have hlen_pos : 1 ≤ ![m, q] e := (isSimpleSubdivision_iff.mp hValid).1 e
    have hi_lt : i.1 + 1 < ![m, q] e := by have := i.2; omega
    have hsol := eq_pathDiffSol_of_recurrence ht hlen_pos hseq0 hseqk hseq_rec
      (i.1 + 1) (by omega)
    have hget_i : seq (i.1 + 1) = x (Sum.inr ⟨e, i⟩) := by
      simp only [seq, show i.1 + 1 ≤ ![m, q] e by omega, ↓reduceIte]
      have h1 := chainWalk_getVert_of_pos_of_lt hValid e (k := i.1 + 1) (by omega) hi_lt
      simpa using congrArg x h1
    rw [← hget_i, hsol, pathDiffSol_scale_eq]
  have heig0 := adjMatrix_mulVec_perronVec_apply hConn (Sum.inl 0)
  rw [sum_neighborFinset_coalescedCycles_inl_zero hm hq, ← ht_eq] at heig0
  have hv1 : perronVec hConn (Sum.inr ⟨0, (⟨0, by omega⟩ : Fin (m - 1))⟩) =
      a * pathDiffSol t m 1 1 1 := hchain 0 (⟨0, by simp; omega⟩ : Fin (![m, q] 0 - 1))
  have hv2 : perronVec hConn (Sum.inr ⟨0, (⟨m - 2, by omega⟩ : Fin (m - 1))⟩) =
      a * pathDiffSol t m 1 1 1 := by
    have h0 := hchain 0 (⟨m - 2, by simp; omega⟩ : Fin (![m, q] 0 - 1))
    change perronVec hConn (Sum.inr ⟨0, (⟨m - 2, by omega⟩ : Fin (m - 1))⟩) =
      a * pathDiffSol t m (m - 2 + 1) 1 1 at h0
    rw [h0, pathDiffSol_symm_one t (k := m) (by omega)]
    congr 2; omega
  have hv3 : perronVec hConn (Sum.inr ⟨1, (⟨0, by omega⟩ : Fin (q - 1))⟩) =
      a * pathDiffSol t q 1 1 1 := hchain 1 (⟨0, by simp; omega⟩ : Fin (![m, q] 1 - 1))
  have hv4 : perronVec hConn (Sum.inr ⟨1, (⟨q - 2, by omega⟩ : Fin (q - 1))⟩) =
      a * pathDiffSol t q 1 1 1 := by
    have h0 := hchain 1 (⟨q - 2, by simp; omega⟩ : Fin (![m, q] 1 - 1))
    change perronVec hConn (Sum.inr ⟨1, (⟨q - 2, by omega⟩ : Fin (q - 1))⟩) =
      a * pathDiffSol t q (q - 2 + 1) 1 1 at h0
    rw [h0, pathDiffSol_symm_one t (k := q) (by omega)]
    congr 2; omega
  rw [hv1, hv2, hv3, hv4] at heig0
  exact mul_left_cancel₀ ha_pos.ne' (by linarith)

/-- Sub-eigenvector strict upper bound for `coalescedCycles m q` (`3 ≤ m`, `3 ≤ q`):
if `2 * f₁(t, m, 1, 1) + 2 * f₁(t, q, 1, 1) < 2 * cosh t`, then `ρ(C(m, q)) < 2 * cosh t`. -/
theorem coalescedCycles_adjSpectralRadius_lt_of_sum_lt {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q)
    {t : ℝ} (ht : 0 < t)
    (hlt : 2 * pathDiffSol t m 1 1 1 + 2 * pathDiffSol t q 1 1 1 < 2 * Real.cosh t) :
    (coalescedCycles m q).adjSpectralRadius < 2 * Real.cosh t := by
  let hValid := isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩
  let y : (Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1)) → ℝ := fun
    | Sum.inl _ => 1
    | Sum.inr ⟨e, i⟩ => pathDiffSol t (![m, q] e) (i.1 + 1) 1 1
  have hy_pos : ∀ z, 0 < y z := by
    rintro (_ | ⟨e, i⟩)
    · exact zero_lt_one
    · exact pathDiffSol_pos_of_pos_of_lt ht (by omega) (by have := i.2; omega)
  have hy_ne : y ≠ 0 := fun h0 ↦ (hy_pos (Sum.inl 0)).ne' (congrFun h0 (Sum.inl 0))
  have hrow0 :
      ((coalescedCycles m q).adjMatrix ℝ *ᵥ y) (Sum.inl 0) =
        2 * pathDiffSol t m 1 1 1 + 2 * pathDiffSol t q 1 1 1 := by
    rw [adjMatrix_mulVec_apply, sum_neighborFinset_coalescedCycles_inl_zero hm hq]
    have h2 : y (Sum.inr ⟨0, (⟨m - 2, by omega⟩ : Fin (m - 1))⟩) = pathDiffSol t m 1 1 1 := by
      change pathDiffSol t m (m - 2 + 1) 1 1 = pathDiffSol t m 1 1 1
      rw [pathDiffSol_symm_one t (k := m) (by omega)]; congr 1; omega
    have h4 : y (Sum.inr ⟨1, (⟨q - 2, by omega⟩ : Fin (q - 1))⟩) = pathDiffSol t q 1 1 1 := by
      change pathDiffSol t q (q - 2 + 1) 1 1 = pathDiffSol t q 1 1 1
      rw [pathDiffSol_symm_one t (k := q) (by omega)]; congr 1; omega
    rw [h2, h4]; dsimp only [y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hle : ∀ z, ((coalescedCycles m q).adjMatrix ℝ *ᵥ y) z ≤ (2 * Real.cosh t) * y z := by
    rintro (b | ⟨e, i⟩)
    · fin_cases b
      change ((coalescedCycles m q).adjMatrix ℝ *ᵥ y) (Sum.inl 0) ≤
        (2 * Real.cosh t) * y (Sum.inl 0)
      rw [hrow0]; dsimp only [y]; linarith
    · let w := chainWalk hValid e
      have hlen : w.length = ![m, q] e := chainWalk_length hValid e
      have hlen_pos : 1 ≤ ![m, q] e := (isSimpleSubdivision_iff.mp hValid).1 e
      have hi_lt : i.1 + 1 < ![m, q] e := by have := i.2; omega
      have hy_get : ∀ r : ℕ, r ≤ ![m, q] e →
          y (w.getVert r) = pathDiffSol t (![m, q] e) r 1 1 := by
        intro r hr
        rcases eq_or_ne r 0 with rfl | hr0
        · rw [Walk.getVert_zero]; exact (pathDiffSol_zero ht hlen_pos 1 1).symm
        · by_cases hrk : r = ![m, q] e
          · subst hrk
            have hrw : w.getVert (![m, q] e) = Sum.inl 0 := by rw [← hlen, Walk.getVert_length]
            rw [hrw]; exact (pathDiffSol_self ht hlen_pos 1 1).symm
          · have h1 := chainWalk_getVert_of_pos_of_lt hValid e (k := r) (by omega) (by omega)
            have h1' : w.getVert r = Sum.inr ⟨e, ⟨r - 1, by omega⟩⟩ := by simpa using h1
            rw [h1']; dsimp only [y]; congr 1; omega
      have hi_eq : (Sum.inr ⟨e, i⟩ : Fin 1 ⊕ Σ e' : Fin 2, Fin (![m, q] e' - 1)) =
          Sum.inr ⟨e, ⟨i.1, by omega⟩⟩ := rfl
      rw [adjMatrix_mulVec_apply, hi_eq, sum_neighborFinset_coalescedCycles_inr hm hq e hi_lt,
        hy_get i.1 (by omega), hy_get (i.1 + 2) (by omega)]
      dsimp only [y]
      linarith [pathDiffSol_recurrence t (![m, q] e) i.1 1 1]
  have hlt0 :
      ((coalescedCycles m q).adjMatrix ℝ *ᵥ y) (Sum.inl 0) < (2 * Real.cosh t) * y (Sum.inl 0) := by
    rw [hrow0]; dsimp only [y]; linarith
  exact (perronFrobenius_subeig_lt (connected_coalescedCycles hm hq) (fun z ↦ (hy_pos z).le) hy_ne
    hle ⟨Sum.inl 0, hlt0⟩).2

end ThetaAndCoalescedPerron

/-! ### 3. Theta-versus-Dumbbell Comparison -/

section ThetaVsDumbbell

/-- For any integers `m ≥ 3` and `p ≥ 1`, `ρ(P(m, p, m)) = ρ(B(m, p, m))`. -/
theorem adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic {m p : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) :
    (thetaBicyclic m p m).adjSpectralRadius = (dumbbellBicyclic m p m).adjSpectralRadius := by
  have hvalid : IsValidThetaParams m p m := by rw [isValidThetaParams_iff]; omega
  obtain ⟨t, ht, ht_eq⟩ :=
    exists_pos_two_mul_cosh_eq (two_lt_adjSpectralRadius_dumbbellBicyclic hm hp hm)
  obtain ⟨hrow0, _, _⟩ := dumbbellBicyclic_branch_eqs hm hp hm ht ht_eq
  let hConnB := connected_dumbbellBicyclic hm hp hm
  let a := perronVec hConnB (Sum.inl 0)
  have ha_pos : 0 < a := perronVec_pos hConnB (Sum.inl 0)
  have hab : perronVec hConnB (Sum.inl 0) = perronVec hConnB (Sum.inl 1) :=
    (dumbbellBicyclic_endpoint_comparison hm hp hm).2.1 rfl
  have hsum_eq :
      pathDiffSol t m 1 1 1 + pathDiffSol t p 1 1 1 + pathDiffSol t m 1 1 1 =
        2 * Real.cosh t := by
    rw [← hab, pathDiffSol_scale_eq t m 1 a, pathDiffSol_scale_eq t p 1 a] at hrow0
    exact (mul_left_cancel₀ ha_pos.ne' (by linarith)).symm
  obtain ⟨hy_pos, hrow_inl, hrow_inr⟩ := thetaBicyclic_adjMatrix_mulVec_pathDiffSol hvalid ht
  have hy_ne : thetaTestVec t m p m ≠ 0 :=
    fun h0 ↦ (hy_pos (Sum.inl 0)).ne' (congrFun h0 (Sum.inl 0))
  have heig :
      (thetaBicyclic m p m).adjMatrix ℝ *ᵥ thetaTestVec t m p m =
        (2 * Real.cosh t) • thetaTestVec t m p m := by
    ext z; rcases z with b | ⟨e, i⟩
    · rw [hrow_inl b, hsum_eq, Pi.smul_apply, smul_eq_mul]; dsimp only [thetaTestVec]; ring
    · rw [hrow_inr e i, Pi.smul_apply, smul_eq_mul]
  exact ((connected_thetaBicyclic hvalid).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    (fun z ↦ (hy_pos z).le) hy_ne heig).symm.trans ht_eq

/-- Strict comparison between theta and dumbbell bicyclic graphs with unequal cycle lengths:
for `3 ≤ m`, `1 ≤ p`, `3 ≤ q`, and `m ≠ q`, `ρ(P(m, p, q)) < ρ(B(m, p, q))`. -/
theorem adjSpectralRadius_thetaBicyclic_lt_dumbbellBicyclic_of_ne {m p q : ℕ} (hm : 3 ≤ m)
    (hp : 1 ≤ p) (hq : 3 ≤ q) (hne : m ≠ q) :
    (thetaBicyclic m p q).adjSpectralRadius < (dumbbellBicyclic m p q).adjSpectralRadius := by
  have hvalid : IsValidThetaParams m p q := by rw [isValidThetaParams_iff]; omega
  obtain ⟨t, ht, ht_eq⟩ :=
    exists_pos_two_mul_cosh_eq (two_lt_adjSpectralRadius_dumbbellBicyclic hm hp hq)
  obtain ⟨hrow0, hrow1, _⟩ := dumbbellBicyclic_branch_eqs hm hp hq ht ht_eq
  let hConnB := connected_dumbbellBicyclic hm hp hq
  let a := perronVec hConnB (Sum.inl 0)
  let b := perronVec hConnB (Sum.inl 1)
  have ha_pos : 0 < a := perronVec_pos hConnB (Sum.inl 0)
  have hb_pos : 0 < b := perronVec_pos hConnB (Sum.inl 1)
  have hab_ne : a ≠ b := by
    obtain ⟨h1, _, h3⟩ := dumbbellBicyclic_endpoint_comparison hm hp hq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (h3 hlt).ne'
    · exact (h1 hgt).ne
  have hcast_p : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
  have hp1_id : pathDiffSol t p 1 a b =
      a * pathDiffSol t p 1 1 1 - (a - b) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
    rw [pathDiffSol_def, pathDiffSol_def]; simp only [Nat.cast_one, one_mul]; ring
  have hpm1_id : pathDiffSol t p (p - 1) a b =
      b * pathDiffSol t p 1 1 1 + (a - b) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
    rw [pathDiffSol_def, pathDiffSol_def, hcast_p]
    have h1 : (p : ℝ) - ((p : ℝ) - 1) = 1 := by ring
    rw [h1]; simp only [Nat.cast_one, one_mul]; ring
  have h1' : Real.cosh t - pathDiffSol t m 1 1 1 - (1 / 2 : ℝ) * pathDiffSol t p 1 1 1 =
      -((a - b) / (2 * a)) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
    rw [pathDiffSol_scale_eq t m 1 a, hp1_id] at hrow0
    have := congrArg (fun z ↦ z / (2 * a)) hrow0
    field_simp [ha_pos.ne'] at this ⊢; linarith
  have h2' : Real.cosh t - pathDiffSol t q 1 1 1 - (1 / 2 : ℝ) * pathDiffSol t p 1 1 1 =
      ((a - b) / (2 * b)) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
    rw [pathDiffSol_scale_eq t q 1 b, hpm1_id] at hrow1
    have := congrArg (fun z ↦ z / (2 * b)) hrow1
    field_simp [hb_pos.ne'] at this ⊢; linarith
  have hdiff :
      2 * Real.cosh t - (pathDiffSol t m 1 1 1 + pathDiffSol t p 1 1 1 + pathDiffSol t q 1 1 1) =
        ((a - b) ^ 2 / (2 * a * b)) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
    have hadd :
        2 * Real.cosh t - (pathDiffSol t m 1 1 1 + pathDiffSol t p 1 1 1 + pathDiffSol t q 1 1 1) =
          ((a - b) / (2 * b) - (a - b) / (2 * a)) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
      linarith
    have hcoef : (a - b) / (2 * b) - (a - b) / (2 * a) = (a - b) ^ 2 / (2 * a * b) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rw [hadd, hcoef]
  have hpos :
      0 < ((a - b) ^ 2 / (2 * a * b)) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) :=
    mul_pos (div_pos (sq_pos_iff.mpr (sub_ne_zero.mpr hab_ne)) (by positivity))
      (div_pos (Real.sinh_pos_iff.mpr ht)
        (Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hp) ht)))
  rw [← ht_eq]
  exact thetaBicyclic_adjSpectralRadius_lt_of_sum_lt hvalid ht (by linarith)

end ThetaVsDumbbell

/-! ### 4. Dumbbell Vertex-Splitting Step -/

section DumbbellStep

/-- Dumbbell vertex-splitting monotonicity: for positive integers with `min(m, p) ≥ q ≥ 3`,
`ρ(B(m, p - 1, q + 2)) ≤ ρ(B(m, p, q))`, with equality if and only if `m = q ∧ p = q`. -/
theorem adjSpectralRadius_dumbbellBicyclic_step_le {m p q : ℕ} (hq : 3 ≤ q) (hmq : q ≤ m)
    (hpq : q ≤ p) :
    (dumbbellBicyclic m (p - 1) (q + 2)).adjSpectralRadius ≤
        (dumbbellBicyclic m p q).adjSpectralRadius ∧
      ((dumbbellBicyclic m (p - 1) (q + 2)).adjSpectralRadius =
          (dumbbellBicyclic m p q).adjSpectralRadius ↔ m = q ∧ p = q) := by
  classical
  have hm : 3 ≤ m := by omega
  have hp : 1 ≤ p := by omega
  let G := dumbbellBicyclic m p q
  let hConn := connected_dumbbellBicyclic hm hp hq
  let V := Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)
  let v : V := Sum.inl 1
  let w₁ : V := Sum.inr ⟨1, (⟨p - 2, by omega⟩ : Fin (p - 1))⟩
  let w₂ : V := Sum.inr ⟨2, (⟨0, by omega⟩ : Fin (q - 1))⟩
  let w₃ : V := Sum.inr ⟨2, (⟨q - 2, by omega⟩ : Fin (q - 1))⟩
  have h12 : w₁ ≠ w₂ := by
    intro h; have hfst : (1 : Fin 3) = 2 := congrArg Sigma.fst (Sum.inr.inj h)
    exact absurd hfst (by decide)
  have h13 : w₁ ≠ w₃ := by
    intro h; have hfst : (1 : Fin 3) = 2 := congrArg Sigma.fst (Sum.inr.inj h)
    exact absurd hfst (by decide)
  have h23 : w₂ ≠ w₃ := by
    intro h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
    dsimp only at this; omega
  let S₁ : Finset V := {w₁, w₂}
  let S₂ : Finset V := {w₃}
  have hdisj : Disjoint S₁ S₂ := by
    simp only [S₁, S₂, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    exact ⟨h13.symm, h23.symm⟩
  have hvw₁ : G.Adj v w₁ := by
    rw [dumbbellBicyclic_adj_inl_inr]; exact Or.inr ⟨rfl, by dsimp only [w₁]; simp; omega⟩
  have hvw₂ : G.Adj v w₂ := by simp [G, v, w₂]
  have hvw₃ : G.Adj v w₃ := by
    rw [dumbbellBicyclic_adj_inl_inr]; exact Or.inr ⟨rfl, by dsimp only [w₃]; simp; omega⟩
  have hnbr_v : S₁ ∪ S₂ = G.neighborFinset v := by
    have hcard_u : (S₁ ∪ S₂).card = 3 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair h12, Finset.card_singleton]
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · simp only [S₁, S₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with (rfl | rfl) | rfl
      · exact hvw₁
      · exact hvw₂
      · exact hvw₃
    · rw [card_neighborFinset_eq_degree, degree_dumbbellBicyclic_inl_one hm hp hq, hcard_u]
  -- Prove that `s(v, w₁)` is a cut edge of `G`.
  have hcut : G.IsBridge s(v, w₁) := by
    rw [isBridge_iff]
    intro hreach
    let inRight : V → Prop := fun
      | Sum.inl 0 => False
      | Sum.inl 1 => True
      | Sum.inr ⟨0, _⟩ => False
      | Sum.inr ⟨1, _⟩ => False
      | Sum.inr ⟨2, _⟩ => True
    have hstep : ∀ {x y : V}, (G.deleteEdges {s(v, w₁)}).Adj x y → inRight x → inRight y := by
      intro x y hadj hx
      rw [deleteEdges_adj] at hadj
      obtain ⟨hGxy, hne_e⟩ := hadj
      rcases x with u | ⟨e₁, i₁⟩ <;> rcases y with w | ⟨e₂, i₂⟩
      · fin_cases u <;> fin_cases w
        · exact hx.elim
        · exact hx.elim
        · rw [dumbbellBicyclic_adj_inl_inl] at hGxy
          obtain ⟨_, e, hl1, _⟩ := hGxy
          fin_cases e <;> simp at hl1 <;> omega
        · trivial
      · fin_cases u
        · exact hx.elim
        · fin_cases e₂
          · simp [G] at hGxy
          · rw [dumbbellBicyclic_adj_inl_inr] at hGxy
            have hi2 : i₂.1 = p - 2 := by
              have := i₂.2; simp at hGxy this; omega
            exfalso; apply hne_e; simp only [Set.mem_singleton_iff]
            have hw : (Sum.inr ⟨1, i₂⟩ : V) = w₁ :=
              congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hi2)))
            exact congrArg (fun z : V ↦ s(v, z)) hw
          · trivial
      · fin_cases e₁
        · exact hx.elim
        · exact hx.elim
        · fin_cases w
          · simp [G] at hGxy
          · trivial
      · fin_cases e₁ <;> fin_cases e₂
        · exact hx.elim
        · exact hx.elim
        · exact hx.elim
        · exact hx.elim
        · exact hx.elim
        · exact hx.elim
        · simp [G] at hGxy
        · simp [G] at hGxy
        · trivial
    obtain ⟨walk⟩ := hreach
    have hpres : ∀ {x y : V}, (G.deleteEdges {s(v, w₁)}).Walk x y → inRight x → inRight y := by
      intro x y walk
      induction walk with
      | nil => exact id
      | @cons _ _ _ h _ ih => exact fun hx ↦ ih (hstep h hx)
    exact hpres walk trivial
  -- Compare Perron vector values at `w₁`, `w₂`, `w₃`.
  obtain ⟨t, ht, ht_eq⟩ :=
    exists_pos_two_mul_cosh_eq (two_lt_adjSpectralRadius_dumbbellBicyclic hm hp hq)
  obtain ⟨_, hx1, hx2⟩ := dumbbellBicyclic_perronVec_eq_pathDiffSol hm hp hq ht ht_eq
  let x := perronVec hConn
  let a := x (Sum.inl 0)
  let b := x (Sum.inl 1)
  have hb_pos : 0 < b := perronVec_pos hConn (Sum.inl 1)
  have hab : a ≤ b := by
    obtain ⟨h1, h2, _⟩ := dumbbellBicyclic_endpoint_comparison hm hp hq
    rcases eq_or_lt_of_le hmq with rfl | hlt
    · exact (h2 rfl).le
    · exact (h1 hlt).le
  have hab_eq_iff : a = b ↔ m = q := by
    obtain ⟨h1, h2, _⟩ := dumbbellBicyclic_endpoint_comparison hm hp hq
    refine ⟨fun heq ↦ ?_, h2⟩
    rcases eq_or_lt_of_le hmq with rfl | hlt
    · rfl
    · exact absurd heq (h1 hlt).ne
  have hxw1 : x w₁ = pathDiffSol t p (p - 1) a b := by
    have h := hx1 ⟨p - 2, by omega⟩
    have h2 : p - 2 + 1 = p - 1 := by omega
    simpa only [w₁, h2] using h
  have hxw2 : x w₂ = b * pathDiffSol t q 1 1 1 := by
    rw [← pathDiffSol_scale_eq]; exact hx2 ⟨0, by omega⟩
  have hxw3 : x w₃ = x w₂ := by
    rw [hxw2]
    have h := hx2 ⟨q - 2, by omega⟩
    rw [pathDiffSol_scale_eq, pathDiffSol_symm_one t (k := q) (by omega)] at h
    have h2 : q - (q - 2 + 1) = 1 := by omega
    simpa only [w₃, h2] using h
  have hdiff_ab :
      b * pathDiffSol t p 1 1 1 - x w₁ =
        (b - a) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
    rw [hxw1, pathDiffSol_def, pathDiffSol_def, Nat.cast_sub hp, Nat.cast_one]
    have h1 : (p : ℝ) - ((p : ℝ) - 1) = 1 := by ring
    rw [h1]; simp only [one_mul]; ring
  have hfac_pos : 0 < Real.sinh t / Real.sinh ((p : ℝ) * t) :=
    div_pos (Real.sinh_pos_iff.mpr ht)
      (Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hp) ht))
  have hstep1 : x w₁ ≤ b * pathDiffSol t p 1 1 1 := by
    have : 0 ≤ (b - a) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) :=
      mul_nonneg (sub_nonneg.mpr hab) hfac_pos.le
    linarith
  have hstep2 : b * pathDiffSol t p 1 1 1 ≤ x w₂ := by
    rw [hxw2]
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left
        (pathDiffSol_one_one_strictAnti ht (by omega) hlt).le hb_pos.le
  have hmin : ∀ w ∈ G.neighborFinset v, x w₁ ≤ x w := by
    intro w hw
    rw [← hnbr_v] at hw
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with (rfl | rfl) | rfl
    · exact le_rfl
    · exact hstep1.trans hstep2
    · rw [hxw3]; exact hstep1.trans hstep2
  have heq_char :
      (G.degree v = 3 ∧ ∀ w ∈ G.neighborFinset v, x w = x w₁) ↔ m = q ∧ p = q := by
    rw [degree_dumbbellBicyclic_inl_one hm hp hq, eq_self_iff_true, true_and]
    constructor
    · intro hall
      have hw2_eq : x w₂ = x w₁ :=
        hall w₂ (hnbr_v ▸ Finset.mem_union_left _ (by simp [S₁]))
      have hs1 : b * pathDiffSol t p 1 1 1 = x w₁ := le_antisymm (by linarith) hstep1
      have hs2 : b * pathDiffSol t p 1 1 1 = x w₂ := by linarith
      have hab_eq : a = b := by
        have h0 : (b - a) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) = 0 := by linarith
        exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hfac_pos.ne')).symm
      have hpq_eq : p = q := by
        rcases eq_or_lt_of_le hpq with rfl | hlt
        · rfl
        · have hlt' := mul_lt_mul_of_pos_left
            (pathDiffSol_one_one_strictAnti ht (by omega) hlt) hb_pos
          rw [← hxw2] at hlt'; linarith
      exact ⟨hab_eq_iff.mp hab_eq, hpq_eq⟩
    · rintro ⟨rfl, rfl⟩ w hw
      have hab_eq : a = b := hab_eq_iff.mpr rfl
      have h0 : b * pathDiffSol t p 1 1 1 - x w₁ = 0 := by
        rw [hdiff_ab, hab_eq, sub_self, zero_mul]
      have hw1_eq : x w₁ = x w₂ := by rw [hxw2]; linarith
      rw [← hnbr_v] at hw
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with (rfl | rfl) | rfl
      · rfl
      · exact hw1_eq.symm
      · rw [hxw3]; exact hw1_eq.symm
  -- Apply Lemma 2.7 (`adjSpectralRadius_splitVertexAtCutEdge_le`).
  have hsplit := adjSpectralRadius_splitVertexAtCutEdge_le hConn hcut ⟨hdisj, hnbr_v⟩
    (by simp [S₁]) (by rw [Finset.card_pair h12]) (by simp [S₂]) hmin
  -- Construct explicit isomorphism `splitVertexAtCutEdge G v w₁ S₁ S₂ ≃g B(m, p - 1, q + 2)`.
  let G' := splitVertexAtCutEdge G v w₁ (S₁ : Set V) (S₂ : Set V)
  let W := Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p - 1, q + 2] e - 1)
  let toD : V ⊕ Unit → W := fun
    | Sum.inl (Sum.inl 0) => Sum.inl 0
    | Sum.inl (Sum.inl 1) => Sum.inr ⟨2, (⟨0, by omega⟩ : Fin (q + 1))⟩
    | Sum.inl (Sum.inr ⟨0, i⟩) => Sum.inr ⟨0, ⟨i.1, i.2⟩⟩
    | Sum.inl (Sum.inr ⟨1, j⟩) =>
      if hj : j.1 < p - 2 then Sum.inr ⟨1, (⟨j.1, by omega⟩ : Fin (p - 2))⟩
      else Sum.inl 1
    | Sum.inl (Sum.inr ⟨2, i⟩) => Sum.inr ⟨2, (⟨i.1 + 1, by have := i.2; simp at this; omega⟩ :
        Fin (q + 1))⟩
    | Sum.inr () => Sum.inr ⟨2, (⟨q, by omega⟩ : Fin (q + 1))⟩
  let ofD : W → V ⊕ Unit := fun
    | Sum.inl 0 => Sum.inl (Sum.inl 0)
    | Sum.inl 1 => Sum.inl w₁
    | Sum.inr ⟨0, i⟩ => Sum.inl (Sum.inr ⟨0, ⟨i.1, i.2⟩⟩)
    | Sum.inr ⟨1, j⟩ => Sum.inl (Sum.inr ⟨1, (⟨j.1, by have := j.2; simp at this; omega⟩ :
        Fin (p - 1))⟩)
    | Sum.inr ⟨2, k⟩ =>
      if hk0 : k.1 = 0 then Sum.inl (Sum.inl 1)
      else if hkq : k.1 < q then Sum.inl (Sum.inr ⟨2, (⟨k.1 - 1, by omega⟩ : Fin (q - 1))⟩)
      else Sum.inr ()
  let eqv : V ⊕ Unit ≃ W :=
    { toFun := toD
      invFun := ofD
      left_inv := by
        rintro ((u | ⟨e, i⟩) | ⟨⟩)
        · fin_cases u <;> simp [toD, ofD]
        · fin_cases e
          · rfl
          · have hi := i.2; simp at hi
            dsimp only [toD]
            split_ifs with hlt
            · dsimp only [ofD]; rfl
            · dsimp only [ofD]; congr 1
              exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
          · have hi := i.2; simp at hi
            have h1 : i.1 + 1 ≠ 0 := by omega
            have h2 : i.1 + 1 < q := by omega
            simp only [toD, ofD, h1, h2, ↓reduceDIte]
            congr 1
        · simp [toD, ofD]; omega
      right_inv := by
        rintro (u | ⟨e, k⟩)
        · fin_cases u
          · rfl
          · simp [ofD, toD, w₁]
        · fin_cases e
          · rfl
          · have hk := k.2; simp at hk
            have hk' : k.1 < p - 2 := by omega
            simp only [ofD, toD, hk', ↓reduceDIte]
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
          · have hk := k.2; simp at hk
            dsimp only [ofD]
            split_ifs with h0 hlt
            · dsimp only [toD]; congr 1
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
            · dsimp only [toD]; congr 1
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
            · dsimp only [toD]; congr 1
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))) }
  have hw1_iff : ∀ (e : Fin 3) (i : Fin (![m, p, q] e - 1)),
      (Sum.inr ⟨e, i⟩ : V) = w₁ ↔ e = 1 ∧ i.1 = p - 2 := by
    intro e i; constructor
    · intro h; have he : e = 1 := congrArg Sigma.fst (Sum.inr.inj h); subst he
      exact ⟨rfl, congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)⟩
    · rintro ⟨rfl, hi⟩; exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
  have hw2_iff : ∀ (e : Fin 3) (i : Fin (![m, p, q] e - 1)),
      (Sum.inr ⟨e, i⟩ : V) = w₂ ↔ e = 2 ∧ i.1 = 0 := by
    intro e i; constructor
    · intro h; have he : e = 2 := congrArg Sigma.fst (Sum.inr.inj h); subst he
      exact ⟨rfl, congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)⟩
    · rintro ⟨rfl, hi⟩; exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
  have hw3_iff : ∀ (e : Fin 3) (i : Fin (![m, p, q] e - 1)),
      (Sum.inr ⟨e, i⟩ : V) = w₃ ↔ e = 2 ∧ i.1 = q - 2 := by
    intro e i; constructor
    · intro h; have he : e = 2 := congrArg Sigma.fst (Sum.inr.inj h); subst he
      exact ⟨rfl, congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)⟩
    · rintro ⟨rfl, hi⟩; exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
  have hS1_mem : ∀ x : V, x ∈ (S₁ : Set V) ↔ x = w₁ ∨ x = w₂ := by
    intro x; simp [S₁]
  have hS2_mem : ∀ x : V, x ∈ (S₂ : Set V) ↔ x = w₃ := by
    intro x; simp [S₂]
  have hmap_inl_inl : ∀ x y : V,
      (dumbbellBicyclic m (p - 1) (q + 2)).Adj (toD (Sum.inl x)) (toD (Sum.inl y)) ↔
        G'.Adj (Sum.inl x) (Sum.inl y) := by
    have haux_inl_inr : ∀ (u : Fin 2) (e : Fin 3) (i : Fin (![m, p, q] e - 1)),
        (dumbbellBicyclic m (p - 1) (q + 2)).Adj (toD (Sum.inl (Sum.inl u)))
            (toD (Sum.inl (Sum.inr ⟨e, i⟩))) ↔
          G'.Adj (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inr ⟨e, i⟩)) := by
      intro u e i
      have hi := i.2
      simp only [G', splitVertexAtCutEdge_adj_inl_inl, hS1_mem, hw1_iff, hw2_iff, v]
      fin_cases u <;> fin_cases e
      · simp at hi; simp [toD, G]
      · simp at hi; dsimp only [toD]
        split_ifs with hlt
        · simp [G]
        · constructor
          · intro h0; rw [dumbbellBicyclic_adj_inl_inl] at h0
            obtain ⟨_, e', hl1, _⟩ := h0
            fin_cases e' <;> simp at hl1 <;> omega
          · simp [G]; omega
      · simp at hi; simp [toD, G]
      · simp at hi; simp [toD, G]
      · simp at hi; dsimp only [toD]
        split_ifs with hlt
        · simp [G]; omega
        · simp [G]; omega
      · simp at hi; simp [toD, G]; omega
    rintro (u | ⟨e₁, i₁⟩) (w | ⟨e₂, i₂⟩)
    · simp only [G', splitVertexAtCutEdge_adj_inl_inl, hS1_mem, v]
      fin_cases u <;> fin_cases w
      · simp [toD, G]
      · simp [toD, G, w₁, w₂]
      · simp [toD, G, w₁, w₂]
      · simp [toD, G]
    · exact haux_inl_inr u e₂ i₂
    · rw [adj_comm, adj_comm (G := G')]
      exact haux_inl_inr w e₁ i₁
    · have hi1 := i₁.2; have hi2 := i₂.2
      simp only [G', splitVertexAtCutEdge_adj_inl_inl, v, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and, false_and, or_false]
      fin_cases e₁ <;> fin_cases e₂
      · simp [toD, G]
      · simp at hi1 hi2; dsimp only [toD]; split_ifs <;> simp [G]
      · simp [toD, G]
      · simp at hi1 hi2; dsimp only [toD]; split_ifs <;> simp [G]
      · simp at hi1 hi2; dsimp only [toD]
        split_ifs with h1 h2 h2
        · simp [G]
        · simp [G]; omega
        · simp [G]; omega
        · simp [G]; omega
      · simp at hi1 hi2; dsimp only [toD]
        split_ifs with h1
        · simp [G]
        · simp [G]; omega
      · simp [toD, G]
      · simp at hi1 hi2; dsimp only [toD]
        split_ifs with h2
        · simp [G]
        · simp [G]; omega
      · simp at hi1 hi2; simp [toD, G]
  have hmap_inl_inr : ∀ x : V,
      (dumbbellBicyclic m (p - 1) (q + 2)).Adj (toD (Sum.inl x)) (toD (Sum.inr ())) ↔
        G'.Adj (Sum.inl x) (Sum.inr ()) := by
    rintro (u | ⟨e, i⟩)
    · simp only [G', splitVertexAtCutEdge_adj_inl_inr, hS2_mem, v]
      fin_cases u
      · simp [toD, G, w₁, w₃]
      · simp [toD, G]; omega
    · have hi := i.2
      simp only [G', splitVertexAtCutEdge_adj_inl_inr, hS2_mem, hw1_iff, hw3_iff, v, ne_eq,
        reduceCtorEq, not_false_eq_true, true_and]
      fin_cases e
      · simp [toD, G]
      · simp at hi; dsimp only [toD]
        split_ifs with hlt
        · simp [G]; omega
        · simp [G]; omega
      · simp at hi; simp [toD, G]; omega
  let iso : G' ≃g dumbbellBicyclic m (p - 1) (q + 2) :=
    { toEquiv := eqv
      map_rel_iff' := by
        rintro (x | ⟨⟩) (y | ⟨⟩)
        · exact hmap_inl_inl x y
        · exact hmap_inl_inr x
        · rw [adj_comm, adj_comm (G := G')]; exact hmap_inl_inr y
        · exact ⟨fun h ↦ ((dumbbellBicyclic m (p - 1) (q + 2)).loopless.irrefl _ h).elim,
            fun h ↦ (splitVertexAtCutEdge_adj_inr_inr G v w₁ (S₁ : Set V) (S₂ : Set V) h).elim⟩ }
  rw [← iso.adjSpectralRadius_eq]
  exact ⟨hsplit.1, hsplit.2.trans heq_char⟩

end DumbbellStep

end Papers.arxiv_2304_06290
