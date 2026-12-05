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

public import Papers.arxiv_2304_06290.Subdivision

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.Hofmeister
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Eigenvalue Analysis and Comparison Lemmas for Bicyclic Graphs

This module formalizes the hyperbolic eigenvalue analysis of Section 3 (lines 289–380) of Jinwon
Choi and Jooyeon Park, *The minimal spectral radius with given independence number*
(`arXiv:2304.06290`):

1. **Path difference-equation solver (`\label{lem:de}`, Lemma 3.6)**: `pathDiffSol`
   $f_i(t, k, a, b) = \frac{b \sinh(it) + a \sinh((k-i)t)}{\sinh(kt)}$, boundary and recurrence
   identities, uniqueness (`eq_pathDiffSol_of_recurrence`), and hyperbolic parameterization
   $\rho = 2 \cosh t$ for $\rho > 2$ (`exists_pos_two_mul_cosh_eq`).
2. **Strict lower bound $\rho > 2$ on $C(m, q)$ and $B(m, p, q)$**:
   `two_lt_adjSpectralRadius_coalescedCycles` and `two_lt_adjSpectralRadius_dumbbellBicyclic`.
3. **Perron vector equations and endpoint comparison on $B(m, p, q)$ (`\label{bperron}`,
   Remark 3.7)**: `dumbbellBicyclic_perronVec_eq_pathDiffSol`, `dumbbellBicyclic_branch_eqs`,
   `pathDiffSol_one_one_strictAnti`, and `dumbbellBicyclic_endpoint_comparison`
   ($m > q \implies a < b$, $m = q \implies a = b$, $m < q \implies b < a$).
4. **Comparison lemmas (`\label{bmpm}` Lemma 3.8 and `\label{b<c}` Lemma 3.9)**:
   - `adjSpectralRadius_dumbbellBicyclic_symm_lt`: $\rho(B(m, p, m)) < \rho(B(m, m, p))$ for
     distinct $m, p \ge 3$.
   - `adjSpectralRadius_dumbbellBicyclic_lt_coalescedCycles`:
     $\rho(B(m, p, q)) < \rho(C(m + p, q))$ for $m \ge q \ge 3$, $p \ge 1$.

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`, Section 3, lines
289–380).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_06290

open SimpleGraph

/-! ### 1. Path Difference Equation Solver (Lemma 3.6) -/

section DifferenceEquation

/-- The hyperbolic interpolating function
$f_i(t, k, a, b) = \frac{b \sinh(i t) + a \sinh((k - i) t)}{\sinh(k t)}$ solving the
second-order path recurrence with parameter `2 * cosh t`. -/
noncomputable def pathDiffSol (t : ℝ) (k i : ℕ) (a b : ℝ) : ℝ :=
  (b * Real.sinh ((i : ℝ) * t) + a * Real.sinh (((k : ℝ) - (i : ℝ)) * t)) /
    Real.sinh ((k : ℝ) * t)

theorem pathDiffSol_def (t : ℝ) (k i : ℕ) (a b : ℝ) :
    pathDiffSol t k i a b =
      (b * Real.sinh ((i : ℝ) * t) + a * Real.sinh (((k : ℝ) - (i : ℝ)) * t)) /
        Real.sinh ((k : ℝ) * t) := rfl

/-- Boundary value at `i = 0`: `f_0(t, k, a, b) = a` whenever `t > 0` and `k ≥ 1`. -/
theorem pathDiffSol_zero {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) (a b : ℝ) :
    pathDiffSol t k 0 a b = a := by
  have hk_pos : (0 : ℝ) < (k : ℝ) * t := mul_pos (Nat.cast_pos.mpr hk) ht
  have hsh_ne : Real.sinh ((k : ℝ) * t) ≠ 0 := (Real.sinh_pos_iff.mpr hk_pos).ne'
  simp [pathDiffSol, hsh_ne]

/-- Boundary value at `i = k`: `f_k(t, k, a, b) = b` whenever `t > 0` and `k ≥ 1`. -/
theorem pathDiffSol_self {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) (a b : ℝ) :
    pathDiffSol t k k a b = b := by
  have hk_pos : (0 : ℝ) < (k : ℝ) * t := mul_pos (Nat.cast_pos.mpr hk) ht
  have hsh_ne : Real.sinh ((k : ℝ) * t) ≠ 0 := (Real.sinh_pos_iff.mpr hk_pos).ne'
  simp [pathDiffSol, hsh_ne]

/-- Hyperbolic three-term identity:
`sinh ((x + 1) t) + sinh ((x - 1) t) = 2 cosh t * sinh (x t)`. -/
private lemma sinh_add_sinh_sub_eq (x t : ℝ) :
    Real.sinh ((x + 1) * t) + Real.sinh ((x - 1) * t) = 2 * Real.cosh t * Real.sinh (x * t) := by
  have h1 : (x + 1) * t = x * t + t := by ring
  have h2 : (x - 1) * t = x * t - t := by ring
  rw [h1, h2, Real.sinh_add, Real.sinh_sub]
  ring

/-- `pathDiffSol t k i a b` satisfies the second-order linear recurrence
`(2 * cosh t) * f_{i + 1} = f_i + f_{i + 2}` for all `i : ℕ`. -/
theorem pathDiffSol_recurrence (t : ℝ) (k i : ℕ) (a b : ℝ) :
    (2 * Real.cosh t) * pathDiffSol t k (i + 1) a b =
      pathDiffSol t k i a b + pathDiffSol t k (i + 2) a b := by
  dsimp only [pathDiffSol]
  rw [← add_div, mul_div_assoc']
  congr 1
  have h1 : (((i + 2 : ℕ) : ℝ) * t) = (((i + 1 : ℕ) : ℝ) + 1) * t := by push_cast; ring
  have h2 : ((i : ℝ) * t) = (((i + 1 : ℕ) : ℝ) - 1) * t := by push_cast; ring
  have h3 : (((k : ℝ) - (i : ℝ)) * t) = (((k : ℝ) - ((i + 1 : ℕ) : ℝ)) + 1) * t := by
    push_cast; ring
  have h4 : (((k : ℝ) - ((i + 2 : ℕ) : ℝ)) * t) = (((k : ℝ) - ((i + 1 : ℕ) : ℝ)) - 1) * t := by
    push_cast; ring
  calc 2 * Real.cosh t *
        (b * Real.sinh (((i + 1 : ℕ) : ℝ) * t) +
          a * Real.sinh (((k : ℝ) - ((i + 1 : ℕ) : ℝ)) * t))
      = b * (2 * Real.cosh t * Real.sinh (((i + 1 : ℕ) : ℝ) * t)) +
          a * (2 * Real.cosh t * Real.sinh (((k : ℝ) - ((i + 1 : ℕ) : ℝ)) * t)) := by ring
    _ = b * (Real.sinh ((((i + 1 : ℕ) : ℝ) + 1) * t) +
            Real.sinh ((((i + 1 : ℕ) : ℝ) - 1) * t)) +
          a * (Real.sinh ((((k : ℝ) - ((i + 1 : ℕ) : ℝ)) + 1) * t) +
            Real.sinh ((((k : ℝ) - ((i + 1 : ℕ) : ℝ)) - 1) * t)) := by
        rw [sinh_add_sinh_sub_eq, sinh_add_sinh_sub_eq]
    _ = (b * Real.sinh ((i : ℝ) * t) + a * Real.sinh (((k : ℝ) - (i : ℝ)) * t)) +
          (b * Real.sinh (((i + 2 : ℕ) : ℝ) * t) +
            a * Real.sinh (((k : ℝ) - ((i + 2 : ℕ) : ℝ)) * t)) := by
        rw [← h1, ← h2, ← h3, ← h4]; ring

/-- Uniqueness for the hyperbolic path difference equation: any sequence `x : ℕ → ℝ` with
`x 0 = a`, `x k = b`, and `(2 * cosh t) * x (i + 1) = x i + x (i + 2)` (`i + 1 < k`, `t > 0`)
equals `pathDiffSol t k i a b` for all `i ≤ k`. -/
theorem eq_pathDiffSol_of_recurrence {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    {x : ℕ → ℝ} (hx0 : x 0 = a) (hxk : x k = b)
    (hrec : ∀ i : ℕ, i + 1 < k → (2 * Real.cosh t) * x (i + 1) = x i + x (i + 2)) :
    ∀ i : ℕ, i ≤ k → x i = pathDiffSol t k i a b := by
  let d : ℕ → ℝ := fun i ↦ x i - pathDiffSol t k i a b
  have hd0 : d 0 = 0 := by simp [d, hx0, pathDiffSol_zero ht hk]
  have hdk : d k = 0 := by simp [d, hxk, pathDiffSol_self ht hk]
  have hd_rec : ∀ i : ℕ, i + 1 < k → d (i + 2) = 2 * Real.cosh t * d (i + 1) - d i := by
    intro i hi
    have h1 := hrec i hi
    have h2 := pathDiffSol_recurrence t k i a b
    dsimp only [d]; linarith
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hd_formula : ∀ i : ℕ, i ≤ k → d i = d 1 * (Real.sinh ((i : ℝ) * t) / Real.sinh t) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hik
      rcases i with _ | _ | j
      · simp [hd0]
      · simp [div_self hsh_pos.ne']
      · have hj1 : j + 1 < k := by omega
        rw [hd_rec j hj1, ih (j + 1) (by omega) (by omega), ih j (by omega) (by omega)]
        have hS : Real.sinh (((j + 2 : ℕ) : ℝ) * t) =
            2 * Real.cosh t * Real.sinh (((j + 1 : ℕ) : ℝ) * t) - Real.sinh ((j : ℝ) * t) := by
          have ha1 : (((j + 2 : ℕ) : ℝ) * t) = (((j + 1 : ℕ) : ℝ) + 1) * t := by push_cast; ring
          have ha2 : ((j : ℝ) * t) = (((j + 1 : ℕ) : ℝ) - 1) * t := by push_cast; ring
          rw [ha1, ha2]
          linarith [sinh_add_sinh_sub_eq ((j + 1 : ℕ) : ℝ) t]
        rw [hS]; ring
  have hd1 : d 1 = 0 := by
    have h := hd_formula k le_rfl
    rw [hdk] at h
    have hshk_pos : 0 < Real.sinh ((k : ℝ) * t) :=
      Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hk) ht)
    have hfrac_ne : Real.sinh ((k : ℝ) * t) / Real.sinh t ≠ 0 :=
      div_ne_zero hshk_pos.ne' hsh_pos.ne'
    exact (mul_eq_zero.mp h.symm).resolve_right hfrac_ne
  intro i hik
  have hdi := hd_formula i hik
  rw [hd1, zero_mul] at hdi
  exact sub_eq_zero.mp hdi

/-- Hyperbolic parameterization for `ρ > 2`: `t = log ((ρ + √(ρ^2 - 4)) / 2)` satisfies `0 < t`
and `2 * cosh t = ρ`. -/
theorem exists_pos_two_mul_cosh_eq {ρ : ℝ} (hρ : 2 < ρ) :
    ∃ t : ℝ, 0 < t ∧ 2 * Real.cosh t = ρ := by
  let s : ℝ := Real.sqrt (ρ ^ 2 - 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = ρ ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  let u : ℝ := (ρ + s) / 2
  have hu_gt1 : 1 < u := by dsimp only [u]; linarith
  refine ⟨Real.log u, Real.log_pos hu_gt1, ?_⟩
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by linarith)]
  dsimp only [u]
  field_simp [show ρ + s ≠ 0 by linarith]
  nlinarith

end DifferenceEquation

/-! ### 2. Strict Lower Bound `ρ > 2` for `C(m, q)` and `B(m, p, q)` -/

section SpectralRadiusGtTwo

/-- Any cycle `cycleGraph m` (`3 ≤ m`) has adjacency spectral radius `2`. -/
theorem adjSpectralRadius_cycleGraph_eq_two {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).adjSpectralRadius = 2 := by
  have : NeZero m := ⟨by omega⟩
  have hreg := isRegularOfDegree_cycleGraph (n := m) (by omega)
  exact hreg.adjSpectralRadius_eq

/-- Every coalesced-cycles graph `C(m, q)` (`3 ≤ m`, `3 ≤ q`) satisfies `2 < ρ(C(m, q))`. -/
theorem two_lt_adjSpectralRadius_coalescedCycles {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) :
    2 < (coalescedCycles m q).adjSpectralRadius := by
  have hle := sum_sq_degree_le_card_mul_adjSpectralRadius_sq (coalescedCycles m q)
  have hsum :
      ∑ v : Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1),
          ((coalescedCycles m q).degree v : ℝ) ^ 2 =
        4 * (Fintype.card (Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1)) : ℝ) + 12 := by
    rw [Fintype.sum_sum_type, Fintype.card_sum]
    simp only [degree_coalescedCycles_inl hm hq, degree_coalescedCycles_inr hm hq,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    ring
  have hcard : (0 : ℝ) < Fintype.card (Fin 1 ⊕ Σ e : Fin 2, Fin (![m, q] e - 1)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hnn : 0 ≤ (coalescedCycles m q).adjSpectralRadius := adjSpectralRadius_nonneg _
  by_contra hle2
  push Not at hle2
  have hsq : (coalescedCycles m q).adjSpectralRadius ^ 2 ≤ 4 := by nlinarith
  nlinarith

/-- Every dumbbell bicyclic graph `B(m, p, q)` (`3 ≤ m`, `1 ≤ p`, `3 ≤ q`) satisfies
`2 < ρ(B(m, p, q))`. -/
theorem two_lt_adjSpectralRadius_dumbbellBicyclic {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p)
    (hq : 3 ≤ q) :
    2 < (dumbbellBicyclic m p q).adjSpectralRadius := by
  have hle := sum_sq_degree_le_card_mul_adjSpectralRadius_sq (dumbbellBicyclic m p q)
  have hsum :
      ∑ v : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1),
          ((dumbbellBicyclic m p q).degree v : ℝ) ^ 2 =
        4 * (Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) : ℝ) + 10 := by
    rw [Fintype.sum_sum_type, Fintype.card_sum]
    simp only [degree_dumbbellBicyclic_inl hm hp hq, degree_dumbbellBicyclic_inr hm hp hq,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, Nat.cast_add,
      Nat.cast_ofNat]
    ring
  have hcard : (0 : ℝ) < Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hnn : 0 ≤ (dumbbellBicyclic m p q).adjSpectralRadius := adjSpectralRadius_nonneg _
  by_contra hle2
  push Not at hle2
  have hsq : (dumbbellBicyclic m p q).adjSpectralRadius ^ 2 ≤ 4 := by nlinarith
  nlinarith

end SpectralRadiusGtTwo

/-! ### 3. Perron Vector Equations and Endpoint Comparison on `B(m, p, q)` -/

section BicyclicPerron

/-- Strict monotonicity of `f_1(t, k, 1, 1)` in `k ≥ 1` for `t > 0`:
`k₁ < k₂ → f_1(t, k₂, 1, 1) < f_1(t, k₁, 1, 1)`. -/
theorem pathDiffSol_one_one_strictAnti {t : ℝ} (ht : 0 < t) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hlt : k₁ < k₂) :
    pathDiffSol t k₂ 1 1 1 < pathDiffSol t k₁ 1 1 1 := by
  suffices hstep : ∀ k : ℕ, 1 ≤ k → pathDiffSol t (k + 1) 1 1 1 < pathDiffSol t k 1 1 1 by
    induction hlt with
    | refl => exact hstep k₁ hk₁
    | @step m hm ih => exact (hstep m (le_trans hk₁ (Nat.le_of_lt hm))).trans ih
  intro k hk
  dsimp only [pathDiffSol]
  simp only [Nat.cast_one, one_mul]
  have hkt_pos : (0 : ℝ) < (k : ℝ) * t := mul_pos (Nat.cast_pos.mpr hk) ht
  have hshk : 0 < Real.sinh ((k : ℝ) * t) := Real.sinh_pos_iff.mpr hkt_pos
  have hshk1 : 0 < Real.sinh (((k + 1 : ℕ) : ℝ) * t) :=
    Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) ht)
  rw [div_lt_div_iff₀ hshk1 hshk]
  have hsh_t : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hch_t : 1 < Real.cosh t := by
    nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t, sq_pos_of_pos hsh_t]
  have hch_kt : 1 < Real.cosh ((k : ℝ) * t) := by
    nlinarith [Real.cosh_sq_sub_sinh_sq ((k : ℝ) * t), Real.cosh_pos ((k : ℝ) * t),
      sq_pos_of_pos hshk]
  have hid :
      (Real.sinh t + Real.sinh ((((k + 1 : ℕ) : ℝ) - 1) * t)) * Real.sinh ((k : ℝ) * t) -
        (Real.sinh t + Real.sinh (((k : ℝ) - 1) * t)) * Real.sinh (((k + 1 : ℕ) : ℝ) * t) =
      -Real.sinh t * (Real.sinh ((k : ℝ) * t) * (Real.cosh t - 1) +
        (Real.cosh ((k : ℝ) * t) - 1) * Real.sinh t) := by
    have ha1 : ((((k + 1 : ℕ) : ℝ) - 1) * t) = (k : ℝ) * t := by push_cast; ring
    have ha2 : (((k + 1 : ℕ) : ℝ) * t) = (k : ℝ) * t + t := by push_cast; ring
    have ha3 : (((k : ℝ) - 1) * t) = (k : ℝ) * t - t := by ring
    rw [ha1, ha2, ha3, Real.sinh_add, Real.sinh_sub]
    have hsc1 := Real.cosh_sq_sub_sinh_sq t
    have hsc2 := Real.cosh_sq_sub_sinh_sq ((k : ℝ) * t)
    nlinarith
  have hpos :
      0 < Real.sinh t * (Real.sinh ((k : ℝ) * t) * (Real.cosh t - 1) +
        (Real.cosh ((k : ℝ) * t) - 1) * Real.sinh t) :=
    mul_pos hsh_t
      (add_pos (mul_pos hshk (sub_pos.mpr hch_t)) (mul_pos (sub_pos.mpr hch_kt) hsh_t))
  linarith

private lemma pathDiffSol_symm (t : ℝ) {k i : ℕ} (hik : i ≤ k) (c : ℝ) :
    pathDiffSol t k i c c = pathDiffSol t k (k - i) c c := by
  dsimp only [pathDiffSol]
  rw [Nat.cast_sub hik]
  have hsub : (k : ℝ) - ((k : ℝ) - (i : ℝ)) = (i : ℝ) := by ring
  rw [hsub]
  congr 1; ring

private lemma pathDiffSol_scale (t : ℝ) (k i : ℕ) (c : ℝ) :
    pathDiffSol t k i c c = c * pathDiffSol t k i 1 1 := by
  dsimp only [pathDiffSol]; ring

private lemma sum_neighborFinset_dumbbellBicyclic_inr {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p)
    (hq : 3 ≤ q) (e : Fin 3) {r : ℕ} (hr : r + 1 < ![m, p, q] e)
    (f : (Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1)) → ℝ) :
    let hValid := isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩
    let w := chainWalk hValid e
    ∑ u ∈ (dumbbellBicyclic m p q).neighborFinset (Sum.inr ⟨e, ⟨r, by omega⟩⟩), f u =
      f (w.getVert r) + f (w.getVert (r + 2)) := by
  intro hValid w
  have hlen : w.length = ![m, p, q] e := chainWalk_length hValid e
  have hget : w.getVert (r + 1) = Sum.inr ⟨e, ⟨r, by omega⟩⟩ := by
    simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) hr
  have hdeg2 : (dumbbellBicyclic m p q).degree (Sum.inr ⟨e, ⟨r, by omega⟩⟩) = 2 :=
    degree_dumbbellBicyclic_inr hm hp hq e ⟨r, by omega⟩
  have hadj_prev : (dumbbellBicyclic m p q).Adj (w.getVert r) (w.getVert (r + 1)) :=
    w.adj_getVert_succ (by omega)
  have hadj_next : (dumbbellBicyclic m p q).Adj (w.getVert (r + 1)) (w.getVert (r + 2)) :=
    w.adj_getVert_succ (by omega)
  have hne_pn : w.getVert r ≠ w.getVert (r + 2) := by
    intro heq
    rcases eq_or_ne r 0 with rfl | hr_pos
    · have h0 : w.getVert 0 = Sum.inl ((![0, 0, 1] : Fin 3 → Fin 2) e) := Walk.getVert_zero w
      by_cases h2lt : 2 < ![m, p, q] e
      · have h2 : w.getVert 2 = Sum.inr ⟨e, ⟨1, by omega⟩⟩ := by
          simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) h2lt
        rw [h0, h2] at heq; cases heq
      · have h2v : w.getVert (0 + 2) = Sum.inl ((![0, 1, 1] : Fin 3 → Fin 2) e) := by
          have h2eq : w.getVert (0 + 2) = w.getVert w.length := congrArg w.getVert (by omega)
          rw [h2eq, Walk.getVert_length]
        rw [h0, h2v] at heq
        fin_cases e
        · simp at hr h2lt; omega
        · simp at heq
        · simp at hr h2lt; omega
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
  have hnbr : (dumbbellBicyclic m p q).neighborFinset (Sum.inr ⟨e, ⟨r, by omega⟩⟩) =
      {w.getVert r, w.getVert (r + 2)} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl
      · rw [← hget]; exact hadj_prev.symm
      · rw [← hget]; exact hadj_next
    · rw [card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hne_pn]
  rw [hnbr, Finset.sum_pair hne_pn]

private lemma sum_neighborFinset_dumbbellBicyclic_inl_zero {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p)
    (hq : 3 ≤ q) (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) → ℝ) :
    ∑ u ∈ (dumbbellBicyclic m p q).neighborFinset (Sum.inl 0), f u =
      f (Sum.inr ⟨0, (⟨0, by omega⟩ : Fin (m - 1))⟩) +
      f (Sum.inr ⟨0, (⟨m - 2, by omega⟩ : Fin (m - 1))⟩) +
      f (if hp1 : p = 1 then Sum.inl 1 else Sum.inr ⟨1, (⟨0, by omega⟩ : Fin (p - 1))⟩) := by
  let v₁ : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1) :=
    Sum.inr ⟨0, (⟨0, by omega⟩ : Fin (m - 1))⟩
  let v₂ : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1) :=
    Sum.inr ⟨0, (⟨m - 2, by omega⟩ : Fin (m - 1))⟩
  let v₃ : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1) :=
    if hp1 : p = 1 then Sum.inl 1 else Sum.inr ⟨1, (⟨0, by omega⟩ : Fin (p - 1))⟩
  have h12 : v₁ ≠ v₂ := by
    intro h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
    dsimp only at this; omega
  have h13 : v₁ ≠ v₃ := by
    dsimp only [v₁, v₃]; split_ifs
    · intro h; cases h
    · intro h
      have hfst : (0 : Fin 3) = 1 := congrArg Sigma.fst (Sum.inr.inj h)
      exact absurd hfst (by decide)
  have h23 : v₂ ≠ v₃ := by
    dsimp only [v₂, v₃]; split_ifs
    · intro h; cases h
    · intro h
      have hfst : (0 : Fin 3) = 1 := congrArg Sigma.fst (Sum.inr.inj h)
      exact absurd hfst (by decide)
  have hnm1 : v₁ ∉ ({v₂, v₃} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
  have hnm2 : v₂ ∉ ({v₃} : Finset _) := by
    simp only [Finset.mem_singleton]; exact h23
  have hnbr : (dumbbellBicyclic m p q).neighborFinset (Sum.inl 0) = {v₁, v₂, v₃} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · simp [v₁]
      · rw [dumbbellBicyclic_adj_inl_inr]; exact Or.inr ⟨rfl, by dsimp only [v₂]; simp; omega⟩
      · dsimp only [v₃]; split_ifs with hp1
        · simp only [dumbbellBicyclic_adj_inl_inl]
          exact ⟨by decide, 1, by simp [hp1], by decide⟩
        · simp
    · rw [card_neighborFinset_eq_degree, degree_dumbbellBicyclic_inl_zero hm hp hq,
        Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2,
        Finset.card_singleton]
  rw [hnbr, Finset.sum_insert hnm1, Finset.sum_insert hnm2, Finset.sum_singleton]
  ring

private lemma sum_neighborFinset_dumbbellBicyclic_inl_one {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p)
    (hq : 3 ≤ q) (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) → ℝ) :
    ∑ u ∈ (dumbbellBicyclic m p q).neighborFinset (Sum.inl 1), f u =
      f (Sum.inr ⟨2, (⟨0, by omega⟩ : Fin (q - 1))⟩) +
      f (Sum.inr ⟨2, (⟨q - 2, by omega⟩ : Fin (q - 1))⟩) +
      f (if hp1 : p = 1 then Sum.inl 0 else Sum.inr ⟨1, (⟨p - 2, by omega⟩ : Fin (p - 1))⟩) := by
  let v₁ : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1) :=
    Sum.inr ⟨2, (⟨0, by omega⟩ : Fin (q - 1))⟩
  let v₂ : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1) :=
    Sum.inr ⟨2, (⟨q - 2, by omega⟩ : Fin (q - 1))⟩
  let v₃ : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1) :=
    if hp1 : p = 1 then Sum.inl 0 else Sum.inr ⟨1, (⟨p - 2, by omega⟩ : Fin (p - 1))⟩
  have h12 : v₁ ≠ v₂ := by
    intro h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
    dsimp only at this; omega
  have h13 : v₁ ≠ v₃ := by
    dsimp only [v₁, v₃]; split_ifs
    · intro h; cases h
    · intro h
      have hfst : (2 : Fin 3) = 1 := congrArg Sigma.fst (Sum.inr.inj h)
      exact absurd hfst (by decide)
  have h23 : v₂ ≠ v₃ := by
    dsimp only [v₂, v₃]; split_ifs
    · intro h; cases h
    · intro h
      have hfst : (2 : Fin 3) = 1 := congrArg Sigma.fst (Sum.inr.inj h)
      exact absurd hfst (by decide)
  have hnm1 : v₁ ∉ ({v₂, v₃} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
  have hnm2 : v₂ ∉ ({v₃} : Finset _) := by
    simp only [Finset.mem_singleton]; exact h23
  have hnbr : (dumbbellBicyclic m p q).neighborFinset (Sum.inl 1) = {v₁, v₂, v₃} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · simp [v₁]
      · rw [dumbbellBicyclic_adj_inl_inr]; exact Or.inr ⟨rfl, by dsimp only [v₂]; simp; omega⟩
      · dsimp only [v₃]; split_ifs with hp1
        · simp only [dumbbellBicyclic_adj_inl_inl]
          exact ⟨by decide, 1, by simp [hp1], by decide⟩
        · rw [dumbbellBicyclic_adj_inl_inr]; exact Or.inr ⟨rfl, by simp; omega⟩
    · rw [card_neighborFinset_eq_degree, degree_dumbbellBicyclic_inl_one hm hp hq,
        Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2,
        Finset.card_singleton]
  rw [hnbr, Finset.sum_insert hnm1, Finset.sum_insert hnm2, Finset.sum_singleton]
  ring

/-- Exact vertex-value formulas for `perronVec` along the three chains of `B(m, p, q)`:
for `a = x (Sum.inl 0)` and `b = x (Sum.inl 1)` and `2 cosh t = ρ(B(m, p, q))`,
- chain `0` (cycle of length `m`): `x (Sum.inr ⟨0, i⟩) = pathDiffSol t m (i + 1) a a`,
- chain `1` (bridge of length `p`): `x (Sum.inr ⟨1, j⟩) = pathDiffSol t p (j + 1) a b`,
- chain `2` (cycle of length `q`): `x (Sum.inr ⟨2, i⟩) = pathDiffSol t q (i + 1) b b`. -/
theorem dumbbellBicyclic_perronVec_eq_pathDiffSol {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p)
    (hq : 3 ≤ q) {t : ℝ} (ht : 0 < t)
    (ht_eq : 2 * Real.cosh t = (dumbbellBicyclic m p q).adjSpectralRadius) :
    let hConn := connected_dumbbellBicyclic hm hp hq
    let x := perronVec hConn
    let a := x (Sum.inl 0)
    let b := x (Sum.inl 1)
    (∀ i : Fin (m - 1), x (Sum.inr ⟨0, i⟩) = pathDiffSol t m (i.1 + 1) a a) ∧
    (∀ j : Fin (p - 1), x (Sum.inr ⟨1, j⟩) = pathDiffSol t p (j.1 + 1) a b) ∧
    (∀ i : Fin (q - 1), x (Sum.inr ⟨2, i⟩) = pathDiffSol t q (i.1 + 1) b b) := by
  intro hConn x a b
  let hValid := isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩
  have hchain : ∀ (e : Fin 3) (α β : ℝ),
      x (Sum.inl ((![0, 0, 1] : Fin 3 → Fin 2) e)) = α →
      x (Sum.inl ((![0, 1, 1] : Fin 3 → Fin 2) e)) = β →
      ∀ i : Fin (![m, p, q] e - 1),
        x (Sum.inr ⟨e, i⟩) = pathDiffSol t (![m, p, q] e) (i.1 + 1) α β := by
    intro e α β hα hβ i
    let w := chainWalk hValid e
    have hlen : w.length = ![m, p, q] e := chainWalk_length hValid e
    let seq : ℕ → ℝ := fun r ↦ if r ≤ ![m, p, q] e then x (w.getVert r) else 0
    have hseq0 : seq 0 = α := by
      simp only [seq, Nat.zero_le, ↓reduceIte, Walk.getVert_zero]
      exact hα
    have hseqk : seq (![m, p, q] e) = β := by
      simp only [seq, le_rfl, ↓reduceIte]
      have hlast : w.getVert (![m, p, q] e) = Sum.inl ((![0, 1, 1] : Fin 3 → Fin 2) e) := by
        rw [← hlen, Walk.getVert_length]
      rw [hlast]; exact hβ
    have hseq_rec : ∀ r : ℕ, r + 1 < ![m, p, q] e →
        (2 * Real.cosh t) * seq (r + 1) = seq r + seq (r + 2) := by
      intro r hr
      have hget : w.getVert (r + 1) = Sum.inr ⟨e, ⟨r, by omega⟩⟩ := by
        simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) hr
      have heig := adjMatrix_mulVec_perronVec_apply hConn (Sum.inr ⟨e, ⟨r, by omega⟩⟩)
      rw [sum_neighborFinset_dumbbellBicyclic_inr hm hp hq e hr, ← ht_eq, ← hget] at heig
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
    rw [← hget_i]; exact hsol
  exact ⟨hchain 0 a a rfl rfl, hchain 1 a b rfl rfl, hchain 2 b b rfl rfl⟩

/-- Branch-vertex equations and endpoint difference identity for the Perron vector of
`B(m, p, q)`:
$$f_1(t, m, 1, 1) - f_1(t, q, 1, 1) =
  (a - b)\left(\frac{1}{2a} + \frac{1}{2b}\right)\frac{\sinh t}{\sinh(p t)}.$$ -/
theorem dumbbellBicyclic_branch_eqs {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q)
    {t : ℝ} (ht : 0 < t)
    (ht_eq : 2 * Real.cosh t = (dumbbellBicyclic m p q).adjSpectralRadius) :
    let hConn := connected_dumbbellBicyclic hm hp hq
    let a := perronVec hConn (Sum.inl 0)
    let b := perronVec hConn (Sum.inl 1)
    2 * a * Real.cosh t = 2 * pathDiffSol t m 1 a a + pathDiffSol t p 1 a b ∧
    2 * b * Real.cosh t = 2 * pathDiffSol t q 1 b b + pathDiffSol t p (p - 1) a b ∧
    pathDiffSol t m 1 1 1 - pathDiffSol t q 1 1 1 =
      (a - b) * (1 / (2 * a) + 1 / (2 * b)) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
  intro hConn a b
  obtain ⟨hx0, hx1, hx2⟩ := dumbbellBicyclic_perronVec_eq_pathDiffSol hm hp hq ht ht_eq
  have hrow0 : 2 * a * Real.cosh t = 2 * pathDiffSol t m 1 a a + pathDiffSol t p 1 a b := by
    have heig0 := adjMatrix_mulVec_perronVec_apply hConn (Sum.inl 0)
    rw [sum_neighborFinset_dumbbellBicyclic_inl_zero hm hp hq, ← ht_eq] at heig0
    have hv0 : perronVec hConn (Sum.inr ⟨0, (⟨0, by omega⟩ : Fin (m - 1))⟩) =
        pathDiffSol t m 1 a a := hx0 ⟨0, by omega⟩
    have hv1 : perronVec hConn (Sum.inr ⟨0, (⟨m - 2, by omega⟩ : Fin (m - 1))⟩) =
        pathDiffSol t m 1 a a := by
      rw [hx0 ⟨m - 2, by omega⟩, pathDiffSol_symm t (k := m) (by omega) a]
      congr 1; dsimp only; omega
    have hv2 : perronVec hConn
        (if hp1 : p = 1 then Sum.inl 1 else Sum.inr ⟨1, (⟨0, by omega⟩ : Fin (p - 1))⟩) =
        pathDiffSol t p 1 a b := by
      split_ifs with hp1
      · subst hp1; exact (pathDiffSol_self ht le_rfl a b).symm
      · exact hx1 ⟨0, by omega⟩
    rw [hv0, hv1, hv2] at heig0
    linarith
  have hrow1 : 2 * b * Real.cosh t = 2 * pathDiffSol t q 1 b b + pathDiffSol t p (p - 1) a b := by
    have heig1 := adjMatrix_mulVec_perronVec_apply hConn (Sum.inl 1)
    rw [sum_neighborFinset_dumbbellBicyclic_inl_one hm hp hq, ← ht_eq] at heig1
    have hv0 : perronVec hConn (Sum.inr ⟨2, (⟨0, by omega⟩ : Fin (q - 1))⟩) =
        pathDiffSol t q 1 b b := hx2 ⟨0, by omega⟩
    have hv1 : perronVec hConn (Sum.inr ⟨2, (⟨q - 2, by omega⟩ : Fin (q - 1))⟩) =
        pathDiffSol t q 1 b b := by
      rw [hx2 ⟨q - 2, by omega⟩, pathDiffSol_symm t (k := q) (by omega) b]
      congr 1; dsimp only; omega
    have hv2 : perronVec hConn
        (if hp1 : p = 1 then Sum.inl 0 else Sum.inr ⟨1, (⟨p - 2, by omega⟩ : Fin (p - 1))⟩) =
        pathDiffSol t p (p - 1) a b := by
      split_ifs with hp1
      · subst hp1; simp only [tsub_self]; exact (pathDiffSol_zero ht le_rfl a b).symm
      · have h1 := hx1 ⟨p - 2, by omega⟩
        have h2 : p - 2 + 1 = p - 1 := by omega
        simpa only [h2] using h1
    rw [hv0, hv1, hv2] at heig1
    linarith
  have ha_pos : 0 < a := perronVec_pos hConn (Sum.inl 0)
  have hb_pos : 0 < b := perronVec_pos hConn (Sum.inl 1)
  have hcast_p : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
  have hp1_id : pathDiffSol t p 1 a b =
      a * pathDiffSol t p 1 1 1 - (a - b) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
    dsimp only [pathDiffSol]; simp only [Nat.cast_one, one_mul]; ring
  have hpm1_id : pathDiffSol t p (p - 1) a b =
      b * pathDiffSol t p 1 1 1 + (a - b) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
    dsimp only [pathDiffSol]
    rw [hcast_p]
    have h1 : (p : ℝ) - ((p : ℝ) - 1) = 1 := by ring
    rw [h1]; simp only [Nat.cast_one, one_mul]; ring
  have heq_diff :
      pathDiffSol t m 1 1 1 - pathDiffSol t q 1 1 1 =
        (a - b) * (1 / (2 * a) + 1 / (2 * b)) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
    have h1 := hrow0
    have h2 := hrow1
    rw [pathDiffSol_scale t m 1 a, hp1_id] at h1
    rw [pathDiffSol_scale t q 1 b, hpm1_id] at h2
    have h1' : Real.cosh t - pathDiffSol t m 1 1 1 - (1 / 2 : ℝ) * pathDiffSol t p 1 1 1 =
        -((a - b) / (2 * a)) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
      have := congrArg (fun z ↦ z / (2 * a)) h1
      field_simp [ha_pos.ne'] at this ⊢
      linarith
    have h2' : Real.cosh t - pathDiffSol t q 1 1 1 - (1 / 2 : ℝ) * pathDiffSol t p 1 1 1 =
        ((a - b) / (2 * b)) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
      have := congrArg (fun z ↦ z / (2 * b)) h2
      field_simp [hb_pos.ne'] at this ⊢
      linarith
    have hsub : pathDiffSol t m 1 1 1 - pathDiffSol t q 1 1 1 =
        ((a - b) / (2 * a) + (a - b) / (2 * b)) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) := by
      linarith
    rw [hsub]; ring
  exact ⟨hrow0, hrow1, heq_diff⟩

/-- **Remark 3.7**: for `B(m, p, q)` (`3 ≤ m`, `1 ≤ p`, `3 ≤ q`), comparing
the cycle lengths `m` and `q` determines the relative ordering of the Perron vector components
at the two branch vertices `u₀ = Sum.inl 0` and `v₀ = Sum.inl 1`:
- `m > q → perronVec hConn (Sum.inl 0) < perronVec hConn (Sum.inl 1)`,
- `m = q → perronVec hConn (Sum.inl 0) = perronVec hConn (Sum.inl 1)`,
- `m < q → perronVec hConn (Sum.inl 1) < perronVec hConn (Sum.inl 0)`. -/
theorem dumbbellBicyclic_endpoint_comparison {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    let hConn := connected_dumbbellBicyclic hm hp hq
    (q < m → perronVec hConn (Sum.inl 0) < perronVec hConn (Sum.inl 1)) ∧
    (m = q → perronVec hConn (Sum.inl 0) = perronVec hConn (Sum.inl 1)) ∧
    (m < q → perronVec hConn (Sum.inl 1) < perronVec hConn (Sum.inl 0)) := by
  intro hConn
  obtain ⟨t, ht, ht_eq⟩ :=
    exists_pos_two_mul_cosh_eq (two_lt_adjSpectralRadius_dumbbellBicyclic hm hp hq)
  obtain ⟨_, _, heq_diff⟩ := dumbbellBicyclic_branch_eqs hm hp hq ht ht_eq
  let a := perronVec hConn (Sum.inl 0)
  let b := perronVec hConn (Sum.inl 1)
  have ha_pos : 0 < a := perronVec_pos hConn (Sum.inl 0)
  have hb_pos : 0 < b := perronVec_pos hConn (Sum.inl 1)
  have hfac_pos : 0 < (1 / (2 * a) + 1 / (2 * b)) * (Real.sinh t / Real.sinh ((p : ℝ) * t)) :=
    mul_pos (by positivity)
      (div_pos (Real.sinh_pos_iff.mpr ht)
        (Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hp) ht)))
  rw [mul_assoc] at heq_diff
  refine ⟨fun hqm ↦ ?_, fun hmq ↦ ?_, fun hmq ↦ ?_⟩
  · have hlt : pathDiffSol t m 1 1 1 - pathDiffSol t q 1 1 1 < 0 :=
      sub_neg.mpr (pathDiffSol_one_one_strictAnti ht (by omega) hqm)
    rw [heq_diff] at hlt
    have hab_neg : a - b < 0 := by nlinarith
    linarith
  · subst hmq
    rw [sub_self, zero_eq_mul] at heq_diff
    rcases heq_diff with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hfac_pos.ne'
  · have hlt : 0 < pathDiffSol t m 1 1 1 - pathDiffSol t q 1 1 1 :=
      sub_pos.mpr (pathDiffSol_one_one_strictAnti ht (by omega) hmq)
    rw [heq_diff] at hlt
    have hab_pos : 0 < a - b := by nlinarith
    linarith

end BicyclicPerron

/-! ### 4. Comparison Lemmas for Bicyclic Graphs -/

section BicyclicComparisons

/-- **Lemma 3.8**: for distinct integers `m, p ≥ 3`,
`ρ(B(m, p, m)) < ρ(B(m, m, p))`. -/
theorem adjSpectralRadius_dumbbellBicyclic_symm_lt {m p : ℕ} (hm : 3 ≤ m) (hp : 3 ≤ p)
    (hne : m ≠ p) :
    (dumbbellBicyclic m p m).adjSpectralRadius < (dumbbellBicyclic m m p).adjSpectralRadius := by
  have hm1 : 1 ≤ m := by omega
  have hp1 : 1 ≤ p := by omega
  let hConn_mmp := connected_dumbbellBicyclic hm hm1 hp
  let hConn_mpm := connected_dumbbellBicyclic hm hp1 hm
  let σ := (dumbbellBicyclic m m p).adjSpectralRadius
  obtain ⟨t, ht, ht_eq⟩ :=
    exists_pos_two_mul_cosh_eq (two_lt_adjSpectralRadius_dumbbellBicyclic hm hm1 hp)
  have hσ_eq : 2 * Real.cosh t = σ := ht_eq
  obtain ⟨hrow0, hrow1, _⟩ := dumbbellBicyclic_branch_eqs hm hm1 hp ht ht_eq
  let a := perronVec hConn_mmp (Sum.inl 0)
  let b := perronVec hConn_mmp (Sum.inl 1)
  have ha_pos : 0 < a := perronVec_pos hConn_mmp (Sum.inl 0)
  have hb_pos : 0 < b := perronVec_pos hConn_mmp (Sum.inl 1)
  have hab_ne : a ≠ b := by
    obtain ⟨h1, _, h3⟩ := dumbbellBicyclic_endpoint_comparison hm hm1 hp
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (h3 hlt).ne'
    · exact (h1 hgt).ne
  -- Construct the vector `y > 0` on `B(m, p, m)` with `y = pathDiffSol t _ _ a a` on every chain.
  let y : (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, m] e - 1)) → ℝ := fun
    | Sum.inl _ => a
    | Sum.inr ⟨e, i⟩ => pathDiffSol t (![m, p, m] e) (i.1 + 1) a a
  have hy_pos : ∀ z, 0 < y z := by
    rintro (u | ⟨e, i⟩)
    · exact ha_pos
    · dsimp only [y, pathDiffSol]
      have h1 : 0 < Real.sinh (((i.1 + 1 : ℕ) : ℝ) * t) :=
        Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) ht)
      have h2 : 0 < Real.sinh (((![m, p, m] e : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) * t) := by
        refine Real.sinh_pos_iff.mpr (mul_pos ?_ ht)
        have hi_lt : i.1 + 1 < ![m, p, m] e := by
          have := i.2; fin_cases e <;> simp at this ⊢ <;> omega
        exact sub_pos.mpr (Nat.cast_lt.mpr hi_lt)
      have h3 : 0 < Real.sinh ((![m, p, m] e : ℝ) * t) := by
        refine Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr ?_) ht)
        fin_cases e <;> simp <;> omega
      exact div_pos (by nlinarith) h3
  have hy_ne : y ≠ 0 := fun h0 ↦ (hy_pos (Sum.inl 0)).ne' (congrFun h0 (Sum.inl 0))
  have hcast_m : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  have hp1_id : pathDiffSol t m 1 a b =
      a * pathDiffSol t m 1 1 1 - (a - b) * (Real.sinh t / Real.sinh ((m : ℝ) * t)) := by
    dsimp only [pathDiffSol]; simp only [Nat.cast_one, one_mul]; ring
  have hpm1_id : pathDiffSol t m (m - 1) a b =
      b * pathDiffSol t m 1 1 1 + (a - b) * (Real.sinh t / Real.sinh ((m : ℝ) * t)) := by
    dsimp only [pathDiffSol]; rw [hcast_m]; have h1 : (m : ℝ) - ((m : ℝ) - 1) = 1 := by ring
    rw [h1]; simp only [Nat.cast_one, one_mul]; ring
  have h1' : Real.cosh t - pathDiffSol t m 1 1 1 - (1 / 2 : ℝ) * pathDiffSol t m 1 1 1 =
      -((a - b) / (2 * a)) * (Real.sinh t / Real.sinh ((m : ℝ) * t)) := by
    have h := hrow0; rw [pathDiffSol_scale t m 1 a, hp1_id] at h
    have := congrArg (fun z ↦ z / (2 * a)) h
    field_simp [ha_pos.ne'] at this ⊢; linarith
  have h2' : Real.cosh t - pathDiffSol t p 1 1 1 - (1 / 2 : ℝ) * pathDiffSol t m 1 1 1 =
      ((a - b) / (2 * b)) * (Real.sinh t / Real.sinh ((m : ℝ) * t)) := by
    have h := hrow1; rw [pathDiffSol_scale t p 1 b, hpm1_id] at h
    have := congrArg (fun z ↦ z / (2 * b)) h
    field_simp [hb_pos.ne'] at this ⊢; linarith
  have hgap :
      σ * a - (2 * pathDiffSol t m 1 a a + pathDiffSol t p 1 a a) =
        ((a - b) ^ 2 / (2 * b)) * (Real.sinh t / Real.sinh ((m : ℝ) * t)) := by
    rw [← hσ_eq, pathDiffSol_scale t m 1 a, pathDiffSol_scale t p 1 a]
    have hadd :
        2 * Real.cosh t - 2 * pathDiffSol t m 1 1 1 - pathDiffSol t p 1 1 1 =
          ((a - b) / (2 * b) - (a - b) / (2 * a)) * (Real.sinh t / Real.sinh ((m : ℝ) * t)) := by
      linarith
    have hmul := congrArg (fun z ↦ a * z) hadd
    have hid : a * ((a - b) / (2 * b) - (a - b) / (2 * a)) = (a - b) ^ 2 / (2 * b) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rw [← mul_assoc, hid] at hmul; linarith
  have hgap_pos : 0 < ((a - b) ^ 2 / (2 * b)) * (Real.sinh t / Real.sinh ((m : ℝ) * t)) :=
    mul_pos (div_pos (sq_pos_iff.mpr (sub_ne_zero.mpr hab_ne)) (by linarith))
      (div_pos (Real.sinh_pos_iff.mpr ht)
        (Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) ht)))
  have hrow_inl0 :
      ((dumbbellBicyclic m p m).adjMatrix ℝ *ᵥ y) (Sum.inl 0) =
        2 * pathDiffSol t m 1 a a + pathDiffSol t p 1 a a := by
    rw [adjMatrix_mulVec_apply, sum_neighborFinset_dumbbellBicyclic_inl_zero hm hp1 hm]
    have h1 : y (Sum.inr ⟨0, (⟨0, by omega⟩ : Fin (m - 1))⟩) = pathDiffSol t m 1 a a := rfl
    have h2 : y (Sum.inr ⟨0, (⟨m - 2, by omega⟩ : Fin (m - 1))⟩) = pathDiffSol t m 1 a a := by
      change pathDiffSol t m (m - 2 + 1) a a = pathDiffSol t m 1 a a
      rw [pathDiffSol_symm t (k := m) (by omega) a]; congr 1; omega
    have h3 : y (if hp1' : p = 1 then Sum.inl 1 else Sum.inr ⟨1, (⟨0, by omega⟩ : Fin (p - 1))⟩) =
        pathDiffSol t p 1 a a := by
      split_ifs
      · omega
      · rfl
    linarith [h1, h2, h3]
  have hrow_inl1 :
      ((dumbbellBicyclic m p m).adjMatrix ℝ *ᵥ y) (Sum.inl 1) =
        2 * pathDiffSol t m 1 a a + pathDiffSol t p 1 a a := by
    rw [adjMatrix_mulVec_apply, sum_neighborFinset_dumbbellBicyclic_inl_one hm hp1 hm]
    have h1 : y (Sum.inr ⟨2, (⟨0, by omega⟩ : Fin (m - 1))⟩) = pathDiffSol t m 1 a a := rfl
    have h2 : y (Sum.inr ⟨2, (⟨m - 2, by omega⟩ : Fin (m - 1))⟩) = pathDiffSol t m 1 a a := by
      change pathDiffSol t m (m - 2 + 1) a a = pathDiffSol t m 1 a a
      rw [pathDiffSol_symm t (k := m) (by omega) a]; congr 1; omega
    have h3 :
        y (if hp1' : p = 1 then Sum.inl 0 else Sum.inr ⟨1, (⟨p - 2, by omega⟩ : Fin (p - 1))⟩) =
        pathDiffSol t p 1 a a := by
      split_ifs
      · omega
      · change pathDiffSol t p (p - 2 + 1) a a = pathDiffSol t p 1 a a
        rw [pathDiffSol_symm t (k := p) (by omega) a]; congr 1; omega
    linarith [h1, h2, h3]
  have hvalid_mpm := isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp1, hm⟩
  have hle_all : ∀ z, ((dumbbellBicyclic m p m).adjMatrix ℝ *ᵥ y) z ≤ σ * y z := by
    rintro (u | ⟨e, i⟩)
    · fin_cases u
      · change ((dumbbellBicyclic m p m).adjMatrix ℝ *ᵥ y) (Sum.inl 0) ≤ σ * y (Sum.inl 0)
        rw [hrow_inl0]; dsimp only [y]; linarith
      · change ((dumbbellBicyclic m p m).adjMatrix ℝ *ᵥ y) (Sum.inl 1) ≤ σ * y (Sum.inl 1)
        rw [hrow_inl1]; dsimp only [y]; linarith
    · let w := chainWalk hvalid_mpm e
      have hlen : w.length = ![m, p, m] e := chainWalk_length hvalid_mpm e
      have hlen_pos : 1 ≤ ![m, p, m] e := (isSimpleSubdivision_iff.mp hvalid_mpm).1 e
      have hi_lt : i.1 + 1 < ![m, p, m] e := by have := i.2; omega
      have hy_get : ∀ r : ℕ, r ≤ ![m, p, m] e →
          y (w.getVert r) = pathDiffSol t (![m, p, m] e) r a a := by
        intro r hr
        rcases eq_or_ne r 0 with rfl | hr0
        · rw [Walk.getVert_zero]
          exact (pathDiffSol_zero ht hlen_pos a a).symm
        · by_cases hrk : r = ![m, p, m] e
          · subst hrk
            have hrw : w.getVert (![m, p, m] e) = Sum.inl ((![0, 1, 1] : Fin 3 → Fin 2) e) := by
              rw [← hlen, Walk.getVert_length]
            rw [hrw]
            exact (pathDiffSol_self ht hlen_pos a a).symm
          · have h1 := chainWalk_getVert_of_pos_of_lt hvalid_mpm e (k := r) (by omega) (by omega)
            have h1' : w.getVert r = Sum.inr ⟨e, ⟨r - 1, by omega⟩⟩ := by simpa using h1
            rw [h1']; dsimp only [y]; congr 1; omega
      have hi_eq : (Sum.inr ⟨e, i⟩ : Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, m] e' - 1)) =
          Sum.inr ⟨e, ⟨i.1, by omega⟩⟩ := rfl
      rw [adjMatrix_mulVec_apply, hi_eq,
        sum_neighborFinset_dumbbellBicyclic_inr hm hp1 hm e hi_lt,
        hy_get i.1 (by omega), hy_get (i.1 + 2) (by omega), ← hσ_eq]
      dsimp only [y]
      linarith [pathDiffSol_recurrence t (![m, p, m] e) i.1 a a]
  have hlt_0 : ((dumbbellBicyclic m p m).adjMatrix ℝ *ᵥ y) (Sum.inl 0) < σ * y (Sum.inl 0) := by
    rw [hrow_inl0]; dsimp only [y]; linarith
  exact (perronFrobenius_subeig_lt hConn_mpm (fun z ↦ (hy_pos z).le) hy_ne hle_all
    ⟨Sum.inl 0, hlt_0⟩).2

/-- **Lemma 3.9**: for integers `m ≥ q ≥ 3` and `p ≥ 1`,
`ρ(B(m, p, q)) < ρ(C(m + p, q))`. -/
theorem adjSpectralRadius_dumbbellBicyclic_lt_coalescedCycles {m p q : ℕ} (hmq : q ≤ m)
    (hq : 3 ≤ q) (hp : 1 ≤ p) :
    (dumbbellBicyclic m p q).adjSpectralRadius <
      (coalescedCycles (m + p) q).adjSpectralRadius := by
  classical
  have hm : 3 ≤ m := by omega
  let hConn := connected_dumbbellBicyclic hm hp hq
  have hx_le : perronVec hConn (Sum.inl 0) ≤ perronVec hConn (Sum.inl 1) := by
    obtain ⟨h1, h2, _⟩ := dumbbellBicyclic_endpoint_comparison hm hp hq
    rcases eq_or_lt_of_le hmq with rfl | hlt
    · exact (h2 rfl).le
    · exact (h1 hlt).le
  -- Rotate the edge incident to `Sum.inl 0` at `w0 = Sum.inr ⟨0, ⟨m - 2, _⟩⟩` to `Sum.inl 1`.
  let w0 : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1) :=
    Sum.inr ⟨0, (⟨m - 2, by omega⟩ : Fin (m - 1))⟩
  have hB0w : (dumbbellBicyclic m p q).Adj (Sum.inl 0) w0 := by
    rw [dumbbellBicyclic_adj_inl_inr]; exact Or.inr ⟨rfl, by dsimp only [w0]; simp; omega⟩
  have hB1w : ¬ (dumbbellBicyclic m p q).Adj (Sum.inl 1) w0 := by
    simp [w0]
  have hw_ne1 : w0 ≠ Sum.inl 1 := by simp [w0]
  have hS_sub : ({w0} : Set _) ⊆
      (dumbbellBicyclic m p q).neighborSet (Sum.inl 0) \
        insert (Sum.inl 1) ((dumbbellBicyclic m p q).neighborSet (Sum.inl 1)) := by
    rintro z rfl
    exact ⟨hB0w, by simp [Set.mem_insert_iff, mem_neighborSet, hw_ne1, hB1w]⟩
  have hrot := adjSpectralRadius_lt_rotateEdges_of_perronVec hConn hx_le hS_sub ⟨w0, rfl⟩
  let Grot := (dumbbellBicyclic m p q).rotateEdges (Sum.inl 1) (Sum.inl 0) {w0}
  have hGrot_adj : ∀ x y, Grot.Adj x y ↔
      ((dumbbellBicyclic m p q).Adj x y ∧
        ¬ ((x = Sum.inl 0 ∧ y = w0) ∨ (y = Sum.inl 0 ∧ x = w0))) ∨
      (x = Sum.inl 1 ∧ y = w0) ∨ (y = Sum.inl 1 ∧ x = w0) := by
    intro x y
    simp only [Grot, rotateEdges_adj, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩)
      · refine Or.inl ⟨h1, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h2 (Or.inl ⟨rfl, rfl, hB0w, hw_ne1, hB1w⟩)
        · exact h2 (Or.inr ⟨rfl, rfl, hB0w, hw_ne1, hB1w⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine Or.inl ⟨h1, ?_⟩
        rintro (⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩)
        · exact h2 (Or.inl ⟨rfl, rfl⟩)
        · exact h2 (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl, hB0w, hw_ne1, hB1w⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, hB0w, hw_ne1, hB1w⟩)
  -- Construct the isomorphism `Grot ≃g coalescedCycles (m + p) q`.
  let toC : (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) →
      (Fin 1 ⊕ Σ e : Fin 2, Fin (![m + p, q] e - 1)) := fun
    | Sum.inl 0 => Sum.inr ⟨0, ⟨p - 1, by simp; omega⟩⟩
    | Sum.inl 1 => Sum.inl 0
    | Sum.inr ⟨0, i⟩ => Sum.inr ⟨0, ⟨p + i.1, by have := i.2; simp at this ⊢; omega⟩⟩
    | Sum.inr ⟨1, j⟩ => Sum.inr ⟨0, ⟨p - 2 - j.1, by have := j.2; simp at this ⊢; omega⟩⟩
    | Sum.inr ⟨2, i⟩ => Sum.inr ⟨1, ⟨i.1, by have := i.2; simp at this ⊢; omega⟩⟩
  let ofC : (Fin 1 ⊕ Σ e : Fin 2, Fin (![m + p, q] e - 1)) →
      (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) := fun
    | Sum.inl 0 => Sum.inl 1
    | Sum.inr ⟨0, k⟩ =>
      if hk : k.1 < p - 1 then Sum.inr ⟨1, ⟨p - 2 - k.1, by simp; omega⟩⟩
      else if hk_eq : k.1 = p - 1 then Sum.inl 0
      else Sum.inr ⟨0, ⟨k.1 - p, by have := k.2; simp at this ⊢; omega⟩⟩
    | Sum.inr ⟨1, i⟩ => Sum.inr ⟨2, ⟨i.1, by have := i.2; simp at this ⊢; omega⟩⟩
  let eqv : (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) ≃
      (Fin 1 ⊕ Σ e : Fin 2, Fin (![m + p, q] e - 1)) :=
    { toFun := toC
      invFun := ofC
      left_inv := by
        rintro (u | ⟨e, i⟩)
        · fin_cases u <;> simp [toC, ofC]
        · fin_cases e
          · have hi := i.2; simp at hi
            dsimp only [toC, ofC]
            split_ifs
            · omega
            · omega
            · congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
          · have hi := i.2; simp at hi
            dsimp only [toC, ofC]
            split_ifs
            · congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
            · omega
            · omega
          · rfl
      right_inv := by
        rintro (u | ⟨e, k⟩)
        · fin_cases u; rfl
        · fin_cases e
          · have hk := k.2; simp at hk
            dsimp only [ofC]
            split_ifs with h1 h2
            · dsimp only [toC]; congr 1
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
            · dsimp only [toC]; congr 1
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
            · dsimp only [toC]; congr 1
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
          · rfl }
  have hw0_iff : ∀ (e : Fin 3) (i : Fin (![m, p, q] e - 1)),
      (Sum.inr ⟨e, i⟩ : Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1)) = w0 ↔
        e = 0 ∧ i.1 = m - 2 := by
    intro e i
    constructor
    · intro h
      have he : e = 0 := congrArg Sigma.fst (Sum.inr.inj h)
      subst he
      have hval := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
      exact ⟨rfl, hval⟩
    · rintro ⟨rfl, hi⟩
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
  have hmap_inl_inr : ∀ (u : Fin 2) (x : Σ e : Fin 3, Fin (![m, p, q] e - 1)),
      (coalescedCycles (m + p) q).Adj (eqv (Sum.inl u)) (eqv (Sum.inr x)) ↔
        Grot.Adj (Sum.inl u) (Sum.inr x) := by
    rintro u ⟨e, i⟩
    rw [hGrot_adj, hw0_iff]
    fin_cases u <;> fin_cases e
    · have hi := i.2; simp at hi
      simp [eqv, toC, w0]; omega
    · have hi := i.2; simp at hi
      simp [eqv, toC, w0]; omega
    · simp [eqv, toC, w0]
    · have hi := i.2; simp at hi
      simp [eqv, toC, w0]; omega
    · have hi := i.2; simp at hi
      simp [eqv, toC, w0]; omega
    · simp [eqv, toC, w0]
  have hmap : ∀ x y, (coalescedCycles (m + p) q).Adj (eqv x) (eqv y) ↔ Grot.Adj x y := by
    rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩)
    · have h01 : (coalescedCycles (m + p) q).Adj (eqv (Sum.inl 0)) (eqv (Sum.inl 1)) ↔
          Grot.Adj (Sum.inl 0) (Sum.inl 1) := by
        rw [hGrot_adj]
        constructor
        · intro h
          have hp1 : p = 1 := by simp [eqv, toC] at h; omega
          subst hp1
          refine Or.inl ⟨?_, by simp [w0]⟩
          rw [dumbbellBicyclic_adj_inl_inl]
          exact ⟨by decide, 1, rfl, by decide⟩
        · rintro (⟨h, _⟩ | ⟨_, hw⟩ | ⟨_, hw⟩)
          · rw [dumbbellBicyclic_adj_inl_inl] at h
            obtain ⟨_, e, hl1, _⟩ := h
            have hp1 : p = 1 := by fin_cases e <;> simp at hl1 <;> omega
            subst hp1; simp [eqv, toC]
          · simp [w0] at hw
          · simp [w0] at hw
      fin_cases u <;> fin_cases v
      · simp [eqv, toC]
      · exact h01
      · rw [adj_comm, adj_comm (G := Grot)]; exact h01
      · simp [eqv, toC]
    · exact hmap_inl_inr u ⟨e₂, i₂⟩
    · rw [adj_comm, adj_comm (G := Grot)]
      exact hmap_inl_inr v ⟨e₁, i₁⟩
    · rw [hGrot_adj]
      simp only [reduceCtorEq, false_and, or_self, not_false_eq_true, and_true, or_false]
      fin_cases e₁ <;> fin_cases e₂
      · have h1 := i₁.2; have h2 := i₂.2; simp at h1 h2
        simp [eqv, toC]; omega
      · have h1 := i₁.2; have h2 := i₂.2; simp at h1 h2
        simp [eqv, toC]; omega
      · simp [eqv, toC]
      · have h1 := i₁.2; have h2 := i₂.2; simp at h1 h2
        simp [eqv, toC]; omega
      · have h1 := i₁.2; have h2 := i₂.2; simp at h1 h2
        simp [eqv, toC]; omega
      · simp [eqv, toC]
      · simp [eqv, toC]
      · simp [eqv, toC]
      · simp [eqv, toC]
  let iso : Grot ≃g coalescedCycles (m + p) q :=
    { toEquiv := eqv, map_rel_iff' := fun {x y} ↦ hmap x y }
  exact hrot.trans_eq (SimpleGraph.Iso.adjSpectralRadius_eq iso)

end BicyclicComparisons

end Papers.arxiv_2304_06290
