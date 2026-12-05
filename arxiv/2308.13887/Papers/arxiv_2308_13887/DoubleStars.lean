module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Bhattacharjya, Hermie Monterde,
   Hiranmoy Pal, "Quantum walks on blow-up graphs", arXiv:2308.13887 (v1),
   https://arxiv.org/abs/2308.13887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Papers.arxiv_2308_13887.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Pretty Good State Transfer on Blow-Ups of Double Stars

This module formalizes the first half of Section 9 of Bikash Bhattacharjya, Hermie Monterde,
and Hiranmoy Pal, *Quantum walks on blow-up graphs* (`arXiv:2308.13887v1`), concerning double
star graphs `S_{k, l}` (represented by canonical `SimpleGraph.doubleStar k l`) and Theorem 11,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_13887.hasPrettyGoodStateTransfer_blowUp_two_doubleStar_pendant_left`:
  Theorem 11(1), absence of PGST at pendants on a side with `2 ≤ k`.
- `Papers.arxiv_2308_13887.hasPrettyGoodStateTransfer_blowUp_two_doubleStar_one_left`:
  Theorem 11(2) (first part), PGST across the two copies of `blowUp 2 (doubleStar 1 l)` at
  the two centers and the degree-1 side's pendant for `1 ≤ l`.
- `Papers.arxiv_2308_13887.hasPrettyGoodStateTransfer_blowUp_two_doubleStar_one_left_right_iff`:
  Theorem 11(2) (second part), PGST at a pendant on the `l`-side of `blowUp 2 (doubleStar 1 l)`
  iff `l = 1`.
- `Papers.arxiv_2308_13887.eigenvalueSupport_doubleStar_diag_center`:
  Theorem 11(3) (eigenvalue support), exact eigenvalue support of a center in `doubleStar k k`.
- `Papers.arxiv_2308_13887.hasPrettyGoodStateTransfer_blowUp_two_doubleStar_diag_iff`:
  Theorem 11(3), PGST between `(0, u)` and `(1, u)` in `blowUp 2 (doubleStar k k)` iff
  `4 * k + 1` is not a square.
- `Papers.arxiv_2308_13887.hasPrettyGoodStateTransfer_blowUp_two_doubleStar_of_linearIndependent`:
  Theorem 11(4), PGST at the center of `blowUp 2 (doubleStar k l)` (`1 ≤ k`, `k ≠ l`) when the
  positive eigenvalues of `doubleStar k l` are linearly independent over `ℚ`.

## Source correspondence

Corresponds to `arXiv_Version_2.tex` (`arXiv:2308.13887v1`),
Section 9 (Theorem 11 / `\label{th11}`).

## Formalization Notes

None in Section 9 (in the proof of Theorem 11(2), the source text writes `k` in place of `\ell`
for the eigenvalue formula of `S_{1, \ell}`, which is resolved directly in our proof; in Theorem
11(4), "all non-zero eigenvalues" means all positive eigenvalues by bipartite `±θ` symmetry, and
`1` need not be `ℚ`-linearly independent of them, e.g. for `S_{2, 18}` with `(√33 ± 3)/2`).
-/

public section

open Filter SimpleGraph
open scoped Matrix Topology

namespace Papers.arxiv_2308_13887

/-! ### 1. Spectral and Blow-Up PGST Helpers -/

section Helpers

private lemma spectralProj_apply_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u v : V) :
    G.spectralProj θ u v = G.spectralProj θ v u :=
  congrArg (fun M : Matrix V V ℝ ↦ M v u) (G.spectralProj_transpose θ)

private lemma mem_eigenvalueSupport_of_eigenvector_apply_ne_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} {z : V → ℝ}
    (hz : G.adjMatrix ℝ *ᵥ z = θ • z) {u : V} (hzu : z u ≠ 0) :
    θ ∈ G.eigenvalueSupport u := by
  rw [G.mem_eigenvalueSupport_iff]; intro h0
  have hdot : (G.spectralProj θ *ᵥ Pi.single u 1) ⬝ᵥ z = 0 := by rw [h0, zero_dotProduct]
  rw [← (G.spectralProj_isSymm θ).eq, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    G.spectralProj_mulVec_eq_self hz, single_dotProduct, one_mul] at hdot
  exact hzu hdot

private lemma not_mem_eigenvalueSupport_of_forall_eigenvector_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} {u : V}
    (hall : ∀ z : V → ℝ, G.adjMatrix ℝ *ᵥ z = θ • z → z u = 0) :
    θ ∉ G.eigenvalueSupport u := by
  rw [G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero, Classical.not_not]
  have heig : G.adjMatrix ℝ *ᵥ (G.spectralProj θ *ᵥ Pi.single u 1) =
      θ • (G.spectralProj θ *ᵥ Pi.single u 1) := by
    rw [Matrix.mulVec_mulVec, G.adjMatrix_mul_spectralProj, Matrix.smul_mulVec]
  simpa [Matrix.mulVec_single_one] using hall _ heig

private lemma spectralProj_mulVec_single_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u : V) :
    G.adjMatrix ℝ *ᵥ (G.spectralProj θ *ᵥ Pi.single u 1) =
      θ • (G.spectralProj θ *ᵥ Pi.single u 1) := by
  rw [Matrix.mulVec_mulVec, G.adjMatrix_mul_spectralProj, Matrix.smul_mulVec]

private lemma hasPrettyGoodStateTransfer_blowUp_two_target_eq {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p q : ZMod 2 × V} (h : (blowUp 2 G).HasPrettyGoodStateTransfer p q) :
    q = (p.1 + 1, p.2) := by
  have : Fact (1 < 2) := ⟨by decide⟩
  let φ : (blowUp 2 G) ≃g (blowUp 2 G) :=
    { toFun := fun x ↦ if x.2 = p.2 then x else (x.1 + 1, x.2)
      invFun := fun x ↦ if x.2 = p.2 then x else (x.1 + 1, x.2)
      left_inv := fun x ↦ by
        by_cases hx : x.2 = p.2
        · simp [hx]
        · simp only [hx, ↓reduceIte]; rcases x with ⟨j, v⟩; fin_cases j <;> rfl
      right_inv := fun x ↦ by
        by_cases hx : x.2 = p.2
        · simp [hx]
        · simp only [hx, ↓reduceIte]; rcases x with ⟨j, v⟩; fin_cases j <;> rfl
      map_rel_iff' := by
        intro a b; by_cases ha : a.2 = p.2 <;> by_cases hb : b.2 = p.2 <;> simp [ha, hb] }
  have hfix : φ q = q := h.aut_eq_of_eq φ (by simp [φ])
  have hq2 : q.2 = p.2 := by
    by_contra hne
    have h1 : q.1 + 1 = q.1 := by
      have hfst := congrArg Prod.fst hfix
      change (if q.2 = p.2 then q else (q.1 + 1, q.2)).1 = q.1 at hfst
      simp [hne] at hfst
    exact one_ne_zero (by linear_combination h1 : (1 : ZMod 2) = 0)
  have hne : p ≠ q := by
    rw [hasPrettyGoodStateTransfer_def] at h; rcases h with ⟨_, _, h⟩
    rw [hasPGSTWith_def] at h; exact h.1
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; simp only at hq2; subst hq2
  have hpq : p1 ≠ q1 := fun heq ↦ hne (by subst heq; rfl)
  fin_cases p1 <;> fin_cases q1
  · exact False.elim (hpq rfl)
  · rfl
  · rfl
  · exact False.elim (hpq rfl)

private lemma not_hasPrettyGoodStateTransfer_blowUp_two_of_zero_mem {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {u : V}
    (h0 : (0 : ℝ) ∈ G.eigenvalueSupport u) (j : ZMod 2) (q : ZMod 2 × V) :
    ¬ (blowUp 2 G).HasPrettyGoodStateTransfer (j, u) q := by
  intro hpgst
  rw [hasPrettyGoodStateTransfer_blowUp_two_target_eq G hpgst] at hpgst; dsimp only at hpgst
  have hsc := ((blowUp 2 G).areStronglyCospectral_def _ _).mp hpgst.areStronglyCospectral 0
  have hpos : 0 < G.spectralProj 0 u u :=
    (G.mem_eigenvalueSupport_iff_spectralProj_diag_pos u 0).mp h0
  have hjne : j ≠ j + 1 := by fin_cases j <;> intro h <;> cases h
  have h00 : (blowUp 2 G).spectralProj 0 (j, u) (j, u) = (1 + G.spectralProj 0 u u) / 2 := by
    rw [spectralProj_blowUp_zero G]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, smul_eq_mul, Nat.cast_ofNat]; ring
  have h01 : (blowUp 2 G).spectralProj 0 (j + 1, u) (j, u) = (G.spectralProj 0 u u - 1) / 2 := by
    rw [spectralProj_blowUp_zero G]
    have hne : ((j + 1, u) : ZMod 2 × V) ≠ (j, u) := fun h ↦ hjne (congrArg Prod.fst h).symm
    simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, zero_sub, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, Matrix.one_apply_eq, smul_eq_mul,
      Nat.cast_ofNat]; ring
  rcases hsc with hplus | hminus
  · have he := congrFun hplus (j, u)
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at he
    rw [spectralProj_apply_comm (blowUp 2 G) 0 (j, u) (j + 1, u)] at he; linarith
  · have he := congrFun hminus (j, u)
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.neg_apply] at he
    rw [spectralProj_apply_comm (blowUp 2 G) 0 (j, u) (j + 1, u)] at he; linarith

private lemma tendsto_finset_sum_helper {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (a : ι → ℂ)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (a i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      exact (h x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma hasPrettyGoodStateTransfer_blowUp_two_of_tendsto {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (τ : ℕ → ℝ)
    (htend : ∀ θ ∈ G.eigenvalueSupport u,
      Filter.Tendsto (fun n ↦ Complex.exp (Complex.I * 2 * (θ : ℂ) * (τ n : ℂ)))
        Filter.atTop (𝓝 (-1))) :
    (blowUp 2 G).HasPrettyGoodStateTransfer (0, u) (1, u) := by
  rw [hasPrettyGoodStateTransfer_def]; refine ⟨-1, τ, ?_⟩; rw [hasPGSTWith_def]
  refine ⟨by intro h; exact zero_ne_one (congrArg Prod.fst h), by norm_num, ?_⟩
  have hsum_diag : ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) = 1 := by
    exact_mod_cast G.sum_spectralProj_eigenvalueSupport_diag u
  have hlim : Filter.Tendsto
      (fun n ↦ ((1 : ℂ) / 2) * ∑ θ ∈ G.eigenvalueSupport u,
        (Complex.exp (Complex.I * 2 * (θ : ℂ) * (τ n : ℂ)) - 1) * (G.spectralProj θ u u : ℂ))
      Filter.atTop
      (𝓝 (((1 : ℂ) / 2) * ∑ θ ∈ G.eigenvalueSupport u,
        ((-1 : ℂ) - 1) * (G.spectralProj θ u u : ℂ))) :=
    Filter.Tendsto.const_mul _ (tendsto_finset_sum_helper _ _ _ fun θ hθ ↦
      ((htend θ hθ).sub tendsto_const_nhds).mul tendsto_const_nhds)
  have hval : ((1 : ℂ) / 2) * ∑ θ ∈ G.eigenvalueSupport u,
      ((-1 : ℂ) - 1) * (G.spectralProj θ u u : ℂ) = -1 := by
    rw [← Finset.mul_sum, hsum_diag]; ring
  rw [hval] at hlim
  refine hlim.congr fun n ↦ ?_
  symm; simpa using quantumWalk_blowUp_apply_of_ne (by decide : 2 ≤ 2) G (τ n)
    (by decide : (0 : ZMod 2) ≠ 1) u

private lemma tendsto_exp_of_hasPrettyGoodStateTransfer_blowUp_two {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {u : V}
    (h0 : (0 : ℝ) ∉ G.eigenvalueSupport u)
    (hpgst : (blowUp 2 G).HasPrettyGoodStateTransfer (0, u) (1, u)) :
    ∃ τ : ℕ → ℝ, ∀ θ ∈ G.eigenvalueSupport u,
      Filter.Tendsto (fun n ↦ Complex.exp (Complex.I * 2 * (θ : ℂ) * (τ n : ℂ)))
        Filter.atTop (𝓝 (-1)) := by
  rw [hasPrettyGoodStateTransfer_def] at hpgst; obtain ⟨γ, τ, hpg⟩ := hpgst
  have h0supp : (0 : ℝ) ∈ (blowUp 2 G).eigenvalueSupport (0, u) := by
    rw [eigenvalueSupport_blowUp (by decide : 2 ≤ 2) G 0 u]; exact Finset.mem_insert_self 0 _
  have hp0 : G.spectralProj 0 u u = 0 := by
    by_contra hne; exact h0 ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u 0).mpr hne)
  have h0neg : (blowUp 2 G).spectralProj 0 (0, u) (1, u) =
      -((blowUp 2 G).spectralProj 0 (0, u) (0, u)) := by
    rw [spectralProj_blowUp_zero G]
    have hne : ((0, u) : ZMod 2 × V) ≠ (1, u) := fun h ↦ zero_ne_one (congrArg Prod.fst h)
    simp [Matrix.sub_apply, Matrix.one_apply_ne hne, Matrix.one_apply_eq, hp0]; ring
  have hγ1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℂ)) Filter.atTop (𝓝 (-γ)) := by
    simpa using hpg.tendsto_exp_of_spectralProj_apply_eq_neg h0supp h0neg
  have hγ : γ = -1 := neg_eq_iff_eq_neg.mp (tendsto_nhds_unique tendsto_const_nhds hγ1).symm
  refine ⟨τ, fun θ hθ ↦ ?_⟩
  have hθ0 : θ ≠ 0 := fun h ↦ h0 (h ▸ hθ)
  have h2θsupp : (2 : ℝ) * θ ∈ (blowUp 2 G).eigenvalueSupport (0, u) := by
    rw [eigenvalueSupport_blowUp (by decide : 2 ≤ 2) G 0 u]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨θ, hθ, by norm_num⟩)
  have h2θeq : (blowUp 2 G).spectralProj ((2 : ℝ) * θ) (0, u) (1, u) =
      (blowUp 2 G).spectralProj ((2 : ℝ) * θ) (0, u) (0, u) := by
    have hspec := spectralProj_blowUp_mul_of_ne_zero (n := 2) G hθ0
    norm_num at hspec; rw [hspec]; simp
  have hlim := hpg.tendsto_exp_of_spectralProj_apply_eq h2θsupp h2θeq
  rw [hγ] at hlim; refine hlim.congr fun n ↦ ?_; congr 1; push_cast; ring

private lemma tendsto_exp_neg_of_tendsto_exp {θ : ℝ} {τ : ℕ → ℝ}
    (h : Filter.Tendsto (fun n ↦ Complex.exp (Complex.I * 2 * (θ : ℂ) * (τ n : ℂ)))
      Filter.atTop (𝓝 (-1))) :
    Filter.Tendsto (fun n ↦ Complex.exp (Complex.I * 2 * ((-θ : ℝ) : ℂ) * (τ n : ℂ)))
      Filter.atTop (𝓝 (-1)) := by
  have hstar : Filter.Tendsto
      (fun n ↦ star (Complex.exp (Complex.I * 2 * (θ : ℂ) * (τ n : ℂ))))
      Filter.atTop (𝓝 (star (-1 : ℂ))) := (Continuous.tendsto continuous_star (-1)).comp h
  have hneg1 : star (-1 : ℂ) = -1 := by simp
  rw [hneg1] at hstar
  refine hstar.congr fun n ↦ ?_
  rw [RCLike.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, map_ofNat]; ring

private lemma exp_two_mul_pi_int_add_half (p : ℤ) :
    Complex.exp (Complex.I * (((2 * p + 1 : ℤ) : ℝ) * Real.pi : ℝ)) = -1 := by
  push_cast
  have h : Complex.I * ((2 * (p : ℂ) + 1) * (Real.pi : ℂ)) =
      (p : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]

private lemma tendsto_exp_of_approx {θ : ℝ} {τ : ℕ → ℝ} {p : ℕ → ℤ} {r : ℕ → ℝ}
    (hr_eq : ∀ k, 2 * θ * τ k - ((2 * p k + 1 : ℤ) : ℝ) * Real.pi = 2 * Real.pi * r k)
    (hr_bound : ∀ k, |r k| < 1 / (2 * Real.pi * ((k : ℝ) + 1))) :
    Filter.Tendsto (fun k ↦ Complex.exp (Complex.I * 2 * (θ : ℂ) * (τ k : ℂ)))
      Filter.atTop (𝓝 (-1)) := by
  let φ : ℕ → ℝ := fun k ↦ 2 * θ * τ k - ((2 * p k + 1 : ℤ) : ℝ) * Real.pi
  have hφ0 : Filter.Tendsto φ Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    rw [Real.norm_eq_abs, show φ k = 2 * Real.pi * r k from hr_eq k,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc 2 * Real.pi * |r k| ≤ 2 * Real.pi * (1 / (2 * Real.pi * ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (hr_bound k).le (by positivity)
      _ = 1 / ((k : ℝ) + 1) := by field_simp [hpi]
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) :=
    Complex.continuous_exp.comp ((continuous_const (y := Complex.I)).mul Complex.continuous_ofReal)
  have hexp := ((hcont.tendsto 0).comp hφ0).mul_const (-1 : ℂ)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hexp
  refine hexp.congr fun k ↦ ?_; dsimp only [Function.comp_apply]
  rw [← exp_two_mul_pi_int_add_half (p k), ← Complex.exp_add]; congr 1; dsimp [φ]; push_cast; ring

private lemma tendsto_exp_sub_one_of_tendsto_exp {θ : ℝ} {q : ℕ → ℤ}
    (h : Filter.Tendsto (fun n ↦ Complex.exp (Complex.I * 2 * (θ : ℂ) * ((Real.pi * q n : ℝ) : ℂ)))
      Filter.atTop (𝓝 (-1))) :
    Filter.Tendsto
      (fun n ↦ Complex.exp (Complex.I * 2 * ((θ - 1 : ℝ) : ℂ) * ((Real.pi * q n : ℝ) : ℂ)))
      Filter.atTop (𝓝 (-1)) := by
  refine h.congr fun n ↦ ?_
  have h2pi : Complex.exp (-(2 * Real.pi * Complex.I * (q n : ℂ))) = 1 := by
    have hrew : -(2 * Real.pi * Complex.I * (q n : ℂ)) =
        (-q n : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hrew, Complex.exp_int_mul_two_pi_mul_I]
  have harg : Complex.I * 2 * ((θ - 1 : ℝ) : ℂ) * ((Real.pi * q n : ℝ) : ℂ) =
      Complex.I * 2 * (θ : ℂ) * ((Real.pi * q n : ℝ) : ℂ) +
        -(2 * Real.pi * Complex.I * (q n : ℂ)) := by push_cast; ring
  rw [harg, Complex.exp_add, h2pi, mul_one]

private lemma hasPrettyGoodStateTransfer_blowUp_two_of_linearIndependent {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    {ι : Type*} [Finite ι] (θ : ι → ℝ)
    (hli : LinearIndependent ℚ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) θ))
    (hsupp : ∀ μ ∈ G.eigenvalueSupport u, ∃ j : ι, μ = θ j ∨ μ = -θ j) :
    (blowUp 2 G).HasPrettyGoodStateTransfer (0, u) (1, u) := by
  have happrox : ∀ k : ℕ, ∃ (q : ℤ) (p : ι → ℤ),
      ∀ j : ι, |(q : ℝ) * θ j - (p j : ℝ) - 1 / 2| < 1 / (2 * Real.pi * ((k : ℝ) + 1)) := fun k ↦
    kronecker_approx_of_linearIndependent θ (fun _ ↦ (1 : ℝ) / 2) hli (by positivity)
  choose q p hqp using happrox
  let τ : ℕ → ℝ := fun k ↦ Real.pi * (q k : ℝ)
  refine hasPrettyGoodStateTransfer_blowUp_two_of_tendsto G u τ fun μ hμ ↦ ?_
  obtain ⟨j, rfl | rfl⟩ := hsupp μ hμ
  · exact tendsto_exp_of_approx (p := fun k ↦ p k j)
      (r := fun k ↦ (q k : ℝ) * θ j - (p k j : ℝ) - 1 / 2)
      (fun k ↦ by dsimp [τ]; push_cast; ring) (fun k ↦ hqp k j)
  · exact tendsto_exp_neg_of_tendsto_exp (tendsto_exp_of_approx (p := fun k ↦ p k j)
      (r := fun k ↦ (q k : ℝ) * θ j - (p k j : ℝ) - 1 / 2)
      (fun k ↦ by dsimp [τ]; push_cast; ring) (fun k ↦ hqp k j))

private lemma hasPrettyGoodStateTransfer_blowUp_two_of_linearIndependent_pos {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    {ι : Type*} [Finite ι] (θ : ι → ℝ) (hli : LinearIndependent ℚ θ)
    (hsupp : ∀ μ ∈ G.eigenvalueSupport u, ∃ j : ι, μ = θ j ∨ μ = -θ j) :
    (blowUp 2 G).HasPrettyGoodStateTransfer (0, u) (1, u) := by
  classical
  by_cases hli1 : LinearIndependent ℚ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) θ)
  · exact hasPrettyGoodStateTransfer_blowUp_two_of_linearIndependent G u θ hli1 hsupp
  · have := Fintype.ofFinite ι
    rw [Fintype.linearIndependent_iff] at hli1
    push Not at hli1
    obtain ⟨c, hc_sum, x₀, hcx₀⟩ := hli1
    let c₀ : ℚ := c (.inl ())
    let d : ι → ℚ := fun i ↦ c (.inr i)
    have hc_eq : (c₀ : ℝ) + ∑ i : ι, (d i : ℝ) * θ i = 0 := by
      rw [Fintype.sum_sum_type] at hc_sum
      simpa [c₀, d, Rat.smul_def] using hc_sum
    have hc₀ : c₀ ≠ 0 := by
      intro h0
      rw [h0, Rat.cast_zero, zero_add] at hc_eq
      have hd0 : ∀ i : ι, d i = 0 := Fintype.linearIndependent_iff.mp hli d
        (by simpa [Rat.smul_def] using hc_eq)
      rcases x₀ with ⟨⟩ | i
      · exact hcx₀ h0
      · exact hcx₀ (hd0 i)
    let qRat : ι → ℚ := fun i ↦ -d i / c₀
    have hq_sum : ∑ i : ι, (qRat i : ℝ) * θ i = 1 := by
      have hc₀' : (c₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc₀
      have hsub : ∑ i : ι, (qRat i : ℝ) * θ i = -(1 / (c₀ : ℝ)) * ∑ i : ι, (d i : ℝ) * θ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [qRat, Rat.cast_div, Rat.cast_neg]
        ring
      rw [hsub]
      have hsum_d : ∑ i : ι, (d i : ℝ) * θ i = -(c₀ : ℝ) := by linarith
      rw [hsum_d]
      field_simp [hc₀']
    let D₀ : ℕ := ∏ i : ι, (qRat i).den
    have hD₀_pos : 0 < D₀ := Finset.prod_pos fun i _ ↦ (qRat i).den_pos
    let D : ℤ := (D₀ : ℤ)
    have hD_ne : D ≠ 0 := Int.natCast_ne_zero.mpr hD₀_pos.ne'
    have hD_cast_ne : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
    have hex_k : ∀ i : ι, ∃ k : ℕ, D₀ = (qRat i).den * k := fun i ↦
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    choose k hk using hex_k
    let a : ι → ℤ := fun i ↦ (qRat i).num * (k i : ℤ)
    have ha_eq : ∀ i : ι, (a i : ℝ) = (D : ℝ) * (qRat i : ℝ) := fun i ↦ by
      have ha_rat : (a i : ℚ) = (D : ℚ) * qRat i := by
        have hden : ((qRat i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qRat i).den_pos.ne'
        refine mul_right_cancel₀ hden ?_
        have hq : qRat i * ((qRat i).den : ℚ) = ((qRat i).num : ℚ) := Rat.mul_den_eq_num (qRat i)
        have hD_fac : ((qRat i).den : ℚ) * (k i : ℚ) = (D₀ : ℚ) := by
          exact_mod_cast (hk i).symm
        dsimp [a, D]
        push_cast
        rw [mul_assoc, mul_comm (k i : ℚ), hD_fac, mul_assoc, hq, mul_comm]
      exact_mod_cast ha_rat
    have hD_sum : (D : ℝ) = ∑ i : ι, (a i : ℝ) * θ i := by
      simp_rw [ha_eq, mul_assoc, ← Finset.mul_sum, hq_sum, mul_one]
    have hex_i₀ : ∃ i₀ : ι, a i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : (D : ℝ) = 0 := by simp [hD_sum, hall]
      exact hD_cast_ne h0
    obtain ⟨i₀, hi₀⟩ := hex_i₀
    let K : ℤ := a i₀
    have hK_ne : K ≠ 0 := hi₀
    have hK_cast_ne : (K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hK_ne
    let ι' := {i : ι // i ≠ i₀}
    let β : ι' → ℝ := fun i ↦ θ i.1 / (D : ℝ)
    have hli_β : LinearIndependent ℚ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) β) := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      let f₀ : ℚ := f (.inl ())
      let g : ι' → ℚ := fun i ↦ f (.inr i)
      have hf_eq : (f₀ : ℝ) + ∑ i : ι', (g i : ℝ) * (θ i.1 / (D : ℝ)) = 0 := by
        rw [Fintype.sum_sum_type] at hf
        simpa [f₀, g, β, Rat.smul_def] using hf
      let b : ι → ℚ := fun j ↦ f₀ * a j + if hj : j = i₀ then 0 else g ⟨j, hj⟩
      have hb_sum : ∑ j : ι, b j • θ j = 0 := by
        have hsplit : ∑ j : ι, (if hj : j = i₀ then (0 : ℝ) else (g ⟨j, hj⟩ : ℝ)) * θ j =
            ∑ i : ι', (g i : ℝ) * θ i.1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp only [↓reduceDIte, zero_mul, zero_add]
          rw [Finset.sum_subtype (p := fun x ↦ x ≠ i₀) (Finset.univ.erase i₀) (fun _ ↦ by simp)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [i.2, ↓reduceDIte]
        have hmulD : (f₀ : ℝ) * (D : ℝ) + ∑ i : ι', (g i : ℝ) * θ i.1 = 0 := by
          have := congrArg (· * (D : ℝ)) hf_eq
          simp only [add_mul, zero_mul, Finset.sum_mul] at this
          have hterm : ∑ i : ι', (g i : ℝ) * (θ i.1 / (D : ℝ)) * (D : ℝ) =
              ∑ i : ι', (g i : ℝ) * θ i.1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [hD_cast_ne]
          rwa [hterm] at this
        simp only [Rat.smul_def, b, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, add_mul,
          Finset.sum_add_distrib]
        have h1 : ∑ j : ι, (f₀ : ℝ) * (a j : ℝ) * θ j = (f₀ : ℝ) * (D : ℝ) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← hD_sum]
        have h2 : ∑ j : ι,
            ((if hj : j = i₀ then (0 : ℚ) else g ⟨j, hj⟩ : ℚ) : ℝ) * θ j =
            ∑ i : ι', (g i : ℝ) * θ i.1 := by
          rw [← hsplit]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = i₀ <;> simp [hj]
        rw [h1, h2]
        exact hmulD
      have hb0 := Fintype.linearIndependent_iff.mp hli b hb_sum
      have hf₀ : f₀ = 0 := by
        have hbi₀ := hb0 i₀
        simp only [b, dite_true, add_zero, mul_eq_zero] at hbi₀
        exact hbi₀.resolve_right (Int.cast_ne_zero.mpr hK_ne)
      intro x
      rcases x with ⟨⟩ | i
      · exact hf₀
      · have hbi := hb0 i.1
        simp only [b, hf₀, zero_mul, zero_add, i.2, ↓reduceDIte] at hbi
        exact hbi
    let Sa : ℤ := ∑ j : ι, a j
    let α : ι' → ℝ := fun i ↦
      1 / (2 * (K : ℝ)) - ((Sa : ℝ) / (2 * (K : ℝ) * (D : ℝ))) * θ i.1
    let M : ℝ := |(K : ℝ)| + (∑ j : ι, |(a j : ℝ)|) + 1
    have hM_pos : 0 < M := by positivity
    let eps : ℕ → ℝ := fun k ↦ 1 / (2 * Real.pi * ((k : ℝ) + 1) * M)
    have happrox : ∀ k : ℕ, ∃ (q : ℤ) (m : ι' → ℤ),
        ∀ i : ι', |(q : ℝ) * β i - (m i : ℝ) - α i| < eps k := fun k ↦
      kronecker_approx_of_linearIndependent β α hli_β (by dsimp [eps]; positivity)
    choose q m hqm using happrox
    let s : ℕ → ℝ := fun k ↦ ((2 * K * q k + Sa : ℤ) : ℝ) / (2 * (D : ℝ))
    let τ : ℕ → ℝ := fun k ↦ Real.pi * s k
    have htend_idx : ∀ j : ι,
        Filter.Tendsto (fun k ↦ Complex.exp (Complex.I * 2 * (θ j : ℂ) * (τ k : ℂ)))
          Filter.atTop (𝓝 (-1)) := by
      intro j
      by_cases hj : j = i₀
      · subst hj
        let p : ℕ → ℤ := fun k ↦ q k - ∑ i : ι', a i.1 * m k i
        let r : ℕ → ℝ := fun k ↦
          -∑ i : ι', (a i.1 : ℝ) * ((q k : ℝ) * β i - (m k i : ℝ) - α i)
        refine tendsto_exp_of_approx (p := p) (r := r) (fun k ↦ ?_) (fun k ↦ ?_)
        · have hKa_eq : (K : ℝ) * θ j = (D : ℝ) - ∑ i : ι', (a i.1 : ℝ) * θ i.1 := by
            have hsplit : ∑ x : ι, (a x : ℝ) * θ x =
                (a j : ℝ) * θ j + ∑ i : ι', (a i.1 : ℝ) * θ i.1 := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
                Finset.sum_subtype (p := fun x ↦ x ≠ j) (Finset.univ.erase j) (fun _ ↦ by simp)]
            dsimp [K]
            linarith [hD_sum, hsplit]
          have hSa_eq : (Sa : ℝ) = (K : ℝ) + ∑ i : ι', (a i.1 : ℝ) := by
            have hsplit : ∑ x : ι, (a x : ℝ) = (a j : ℝ) + ∑ i : ι', (a i.1 : ℝ) := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
                Finset.sum_subtype (p := fun x ↦ x ≠ j) (Finset.univ.erase j) (fun _ ↦ by simp)]
            dsimp [Sa, K]
            push_cast
            exact hsplit
          have hterm : ∀ i : ι',
              (K : ℝ) * ((q k : ℝ) * β i - (m k i : ℝ) - α i) =
                s k * θ i.1 - (K : ℝ) * (m k i : ℝ) - 1 / 2 := fun i ↦ by
            dsimp [β, α, s]
            field_simp [hK_cast_ne, hD_cast_ne]
            push_cast
            ring
          refine mul_left_cancel₀ hK_cast_ne ?_
          have hK_lhs : (K : ℝ) * (2 * θ j * τ k - ((2 * p k + 1 : ℤ) : ℝ) * Real.pi) =
              Real.pi * (2 * s k * ((K : ℝ) * θ j) -
                (K : ℝ) * ((2 * (q k : ℝ) - 2 * ∑ i : ι', (a i.1 : ℝ) * (m k i : ℝ) + 1))) := by
            dsimp [τ, p]
            push_cast
            ring
          have hK_rhs : (K : ℝ) * (2 * Real.pi * r k) =
              Real.pi * (-2 * ∑ i : ι',
                (a i.1 : ℝ) * ((K : ℝ) * ((q k : ℝ) * β i - (m k i : ℝ) - α i))) := by
            dsimp [r]
            simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hK_lhs, hK_rhs]
          congr 1
          have h2sD : 2 * s k * (D : ℝ) = 2 * (K : ℝ) * (q k : ℝ) + (Sa : ℝ) := by
            dsimp [s]
            push_cast
            field_simp [hD_cast_ne]
          have hsum_combine :
              ∑ i : ι', (a i.1 : ℝ) - 2 * s k * ∑ i : ι', (a i.1 : ℝ) * θ i.1 +
                (K : ℝ) * (2 * ∑ i : ι', (a i.1 : ℝ) * (m k i : ℝ)) =
              -2 * ∑ i : ι', (a i.1 : ℝ) * (s k * θ i.1 - (K : ℝ) * (m k i : ℝ) - 1 / 2) := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hKa_eq]
          calc 2 * s k * ((D : ℝ) - ∑ i : ι', (a i.1 : ℝ) * θ i.1) -
                (K : ℝ) * (2 * (q k : ℝ) - 2 * ∑ i : ι', (a i.1 : ℝ) * (m k i : ℝ) + 1)
              = 2 * s k * (D : ℝ) - 2 * s k * ∑ i : ι', (a i.1 : ℝ) * θ i.1 -
                  (2 * (K : ℝ) * (q k : ℝ) -
                    (K : ℝ) * (2 * ∑ i : ι', (a i.1 : ℝ) * (m k i : ℝ)) + (K : ℝ)) := by ring
            _ = ∑ i : ι', (a i.1 : ℝ) - 2 * s k * ∑ i : ι', (a i.1 : ℝ) * θ i.1 +
                  (K : ℝ) * (2 * ∑ i : ι', (a i.1 : ℝ) * (m k i : ℝ)) := by
                rw [h2sD, hSa_eq]; ring
            _ = -2 * ∑ i : ι', (a i.1 : ℝ) * (s k * θ i.1 - (K : ℝ) * (m k i : ℝ) - 1 / 2) :=
                hsum_combine
            _ = -2 * ∑ i : ι',
                  (a i.1 : ℝ) * ((K : ℝ) * ((q k : ℝ) * β i - (m k i : ℝ) - α i)) := by
                congr 2; exact funext fun i ↦ congrArg _ (hterm i).symm
        · have hle : |r k| ≤ ∑ i : ι', |(a i.1 : ℝ)| * |(q k : ℝ) * β i - (m k i : ℝ) - α i| := by
            dsimp [r]
            rw [abs_neg]
            calc |∑ i : ι', (a i.1 : ℝ) * ((q k : ℝ) * β i - (m k i : ℝ) - α i)|
                ≤ ∑ i : ι', |(a i.1 : ℝ) * ((q k : ℝ) * β i - (m k i : ℝ) - α i)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ i : ι', |(a i.1 : ℝ)| * |(q k : ℝ) * β i - (m k i : ℝ) - α i| := by
                  simp_rw [abs_mul]
          have hsum_le : ∑ i : ι', |(a i.1 : ℝ)| * |(q k : ℝ) * β i - (m k i : ℝ) - α i| ≤
              (∑ i : ι', |(a i.1 : ℝ)|) * eps k := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hqm k i).le (abs_nonneg _)
          have hsum_lt_M : ∑ i : ι', |(a i.1 : ℝ)| < M := by
            have hsub : ∑ i : ι', |(a i.1 : ℝ)| ≤ ∑ x : ι, |(a x : ℝ)| := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
                Finset.sum_subtype (p := fun x ↦ x ≠ j) (Finset.univ.erase j) (fun _ ↦ by simp)]
              linarith [abs_nonneg (a j : ℝ)]
            dsimp [M]
            linarith [abs_nonneg (K : ℝ)]
          have heps_pos : 0 < eps k := by dsimp [eps]; positivity
          have hMeps : M * eps k = 1 / (2 * Real.pi * ((k : ℝ) + 1)) := by
            dsimp [eps]
            have hM0 : M ≠ 0 := hM_pos.ne'
            field_simp [hM0]
          calc |r k| ≤ (∑ i : ι', |(a i.1 : ℝ)|) * eps k := hle.trans hsum_le
            _ < M * eps k := mul_lt_mul_of_pos_right hsum_lt_M heps_pos
            _ = 1 / (2 * Real.pi * ((k : ℝ) + 1)) := hMeps
      · let i : ι' := ⟨j, hj⟩
        let p : ℕ → ℤ := fun k ↦ K * m k i
        let r : ℕ → ℝ := fun k ↦ (K : ℝ) * ((q k : ℝ) * β i - (m k i : ℝ) - α i)
        refine tendsto_exp_of_approx (p := p) (r := r) (fun k ↦ ?_) (fun k ↦ ?_)
        · dsimp [τ, p, r, s, β, α, i]
          push_cast
          field_simp [hK_cast_ne, hD_cast_ne]
          ring
        · have hK_lt_M : |(K : ℝ)| < M := by
            have hsum_nn : 0 ≤ ∑ x : ι, |(a x : ℝ)| :=
              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            dsimp [M]
            linarith
          have heps_pos : 0 < eps k := by dsimp [eps]; positivity
          have hMeps : M * eps k = 1 / (2 * Real.pi * ((k : ℝ) + 1)) := by
            dsimp [eps]
            have hM0 : M ≠ 0 := hM_pos.ne'
            field_simp [hM0]
          calc |r k| = |(K : ℝ)| * |(q k : ℝ) * β i - (m k i : ℝ) - α i| := by
                dsimp [r]; rw [abs_mul]
            _ ≤ |(K : ℝ)| * eps k := mul_le_mul_of_nonneg_left (hqm k i).le (abs_nonneg _)
            _ < M * eps k := mul_lt_mul_of_pos_right hK_lt_M heps_pos
            _ = 1 / (2 * Real.pi * ((k : ℝ) + 1)) := hMeps
    refine hasPrettyGoodStateTransfer_blowUp_two_of_tendsto G u τ fun μ hμ ↦ ?_
    obtain ⟨j, rfl | rfl⟩ := hsupp μ hμ
    · exact htend_idx j
    · exact tendsto_exp_neg_of_tendsto_exp (htend_idx j)

private lemma linearIndependent_one_singleton {x : ℝ} (hx : Irrational x) :
    LinearIndependent ℚ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ x)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fintype.sum_sum_type] at hc
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl,
    Sum.elim_inr, Rat.smul_def, mul_one] at hc
  have hc1 : c (.inr ()) = 0 := by
    by_contra hne
    have hxrat : x = ((-c (.inl ()) / c (.inr ()) : ℚ) : ℝ) := by
      push_cast; have hne' : (c (.inr ()) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      field_simp [hne']; linarith
    exact hx ⟨-c (.inl ()) / c (.inr ()), hxrat.symm⟩
  have hc0 : c (.inl ()) = 0 := by
    rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hc; exact Rat.cast_eq_zero.mp hc
  intro i; rcases i with ⟨⟩ | ⟨⟩ <;> assumption

private lemma irrational_sqrt_sq_add_one {n : ℕ} (hn : 1 ≤ n) :
    Irrational (Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ))) := by
  rw [irrational_sqrt_natCast_iff]; rintro ⟨u, hu⟩
  have : n < u := by nlinarith
  have : u < n + 1 := by nlinarith
  omega

end Helpers

/-! ### 2. Double Star Graphs and Theorem 11 -/

section DoubleStar

private lemma doubleStar_adjMatrix_mulVec_eq_iff (k l : ℕ) (θ : ℝ)
    (y : Option (Fin k) ⊕ Option (Fin l) → ℝ) :
    (SimpleGraph.doubleStar k l).adjMatrix ℝ *ᵥ y = θ • y ↔
      (y (.inr none) + ∑ i : Fin k, y (.inl (some i)) = θ * y (.inl none)) ∧
      (y (.inl none) + ∑ j : Fin l, y (.inr (some j)) = θ * y (.inr none)) ∧
      (∀ i : Fin k, y (.inl none) = θ * y (.inl (some i))) ∧
      (∀ j : Fin l, y (.inr none) = θ * y (.inr (some j))) := by
  have hu : ((SimpleGraph.doubleStar k l).adjMatrix ℝ *ᵥ y) (.inl none) =
      y (.inr none) + ∑ i : Fin k, y (.inl (some i)) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp [adjMatrix_apply, add_comm]
  have hv : ((SimpleGraph.doubleStar k l).adjMatrix ℝ *ᵥ y) (.inr none) =
      y (.inl none) + ∑ j : Fin l, y (.inr (some j)) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp [adjMatrix_apply]
  have hw : ∀ i : Fin k,
      ((SimpleGraph.doubleStar k l).adjMatrix ℝ *ᵥ y) (.inl (some i)) = y (.inl none) := by
    intro i; rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (.inl none)]
    · simp [adjMatrix_apply]
    · intro x hx; rcases x with (_ | i') | (_ | j') <;> simp_all [adjMatrix_apply]
  have hx : ∀ j : Fin l,
      ((SimpleGraph.doubleStar k l).adjMatrix ℝ *ᵥ y) (.inr (some j)) = y (.inr none) := by
    intro j; rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (.inr none)]
    · simp [adjMatrix_apply]
    · intro x hx; rcases x with (_ | i') | (_ | j') <;> simp_all [adjMatrix_apply]
  constructor
  · intro h; refine ⟨?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · have := congrFun h (.inl none); simp only [Pi.smul_apply, smul_eq_mul, hu] at this; exact this
    · have := congrFun h (.inr none); simp only [Pi.smul_apply, smul_eq_mul, hv] at this; exact this
    · have := congrFun h (.inl (some i)); simp only [Pi.smul_apply, smul_eq_mul, hw] at this
      exact this
    · have := congrFun h (.inr (some j)); simp only [Pi.smul_apply, smul_eq_mul, hx] at this
      exact this
  · rintro ⟨h1, h2, h3, h4⟩; ext x; rcases x with (_ | i) | (_ | j)
    · simp [hu, h1]
    · simp [hw, h3 i]
    · simp [hv, h2]
    · simp [hx, h4 j]

/-- **Theorem 11(1)**: If `2 ≤ k`, then for every pendant `w = Sum.inl (some i)`
at the left center `Sum.inl none` and every vertex `q` of `blowUp 2 (SimpleGraph.doubleStar k l)`,
PGST does not occur between `(0, w)` and `q`. -/
theorem hasPrettyGoodStateTransfer_blowUp_two_doubleStar_pendant_left {k l : ℕ} (hk : 2 ≤ k)
    (i : Fin k) (q : ZMod 2 × (Option (Fin k) ⊕ Option (Fin l))) :
    ¬ (blowUp 2 (SimpleGraph.doubleStar k l)).HasPrettyGoodStateTransfer
      (0, Sum.inl (some i)) q := by
  refine not_hasPrettyGoodStateTransfer_blowUp_two_of_zero_mem (SimpleGraph.doubleStar k l) ?_ 0 q
  let i' : Fin k := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hii' : i ≠ i' := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [i'] at hv; split_ifs at hv <;> omega
  let z : Option (Fin k) ⊕ Option (Fin l) → ℝ := fun x ↦
    if x = .inl (some i) then 1 else if x = .inl (some i') then -1 else 0
  refine mem_eigenvalueSupport_of_eigenvector_apply_ne_zero (SimpleGraph.doubleStar k l) (z := z)
    ?_ (by simp [z])
  rw [doubleStar_adjMatrix_mulVec_eq_iff]
  refine ⟨?_, by simp [z], by simp [z], by simp [z]⟩
  rw [Finset.sum_eq_add i i' hii' (fun r _ hr ↦ by simp [z, hr.1, hr.2]) (by simp) (by simp)]
  simp [z, hii'.symm]

private noncomputable def doubleStarOneLeftRoot (l : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt (((l : ℝ) + 2 + s * Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2)

private lemma doubleStarOneLeftRoot_sq {l : ℕ} (hl : 1 ≤ l) {s : ℝ} (hs : s ^ 2 = 1) :
    (doubleStarOneLeftRoot l s) ^ 2 = ((l : ℝ) + 2 + s * Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2 := by
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have hsq_lt : Real.sqrt ((l : ℝ) ^ 2 + 4) < (l : ℝ) + 2 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  have hneg1_le : -1 ≤ s := by nlinarith
  exact Real.sq_sqrt (by nlinarith [Real.sqrt_nonneg ((l : ℝ) ^ 2 + 4)])

private lemma doubleStarOneLeftRoot_pos {l : ℕ} (hl : 1 ≤ l) {s : ℝ} (hs : s ^ 2 = 1) :
    0 < doubleStarOneLeftRoot l s := by
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have hsq_lt : Real.sqrt ((l : ℝ) ^ 2 + 4) < (l : ℝ) + 2 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  have hneg1_le : -1 ≤ s := by nlinarith
  exact Real.sqrt_pos.mpr (by nlinarith [Real.sqrt_nonneg ((l : ℝ) ^ 2 + 4)])

private lemma not_isSquare_sq_add_four {l : ℕ} (hl : 1 ≤ l) : ¬ IsSquare (l ^ 2 + 4) := by
  rintro ⟨r, hr⟩
  have hlt1 : l < r := by nlinarith
  have hlt2 : r < l + 2 := by nlinarith
  have hr1 : r = l + 1 := by omega
  subst r; ring_nf at hr; omega

private lemma doubleStarOneLeft_linearIndependent {l : ℕ} (hl : 2 ≤ l) :
    LinearIndependent ℚ
      (Sum.elim (fun _ : Unit ↦ (1 : ℝ))
        (fun b : Bool ↦ doubleStarOneLeftRoot l (if b then 1 else -1))) := by
  let θp := doubleStarOneLeftRoot l 1; let θm := doubleStarOneLeftRoot l (-1)
  have hl1 : 1 ≤ l := by omega
  have hp_pos : 0 < θp := doubleStarOneLeftRoot_pos hl1 (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hm_pos : 0 < θm := doubleStarOneLeftRoot_pos hl1 (by norm_num : (-1 : ℝ) ^ 2 = 1)
  have hθp2 : θp ^ 2 = ((l : ℝ) + 2 + Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2 := by
    simpa [θp] using doubleStarOneLeftRoot_sq hl1 (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hθm2 : θm ^ 2 = ((l : ℝ) + 2 - Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2 := by
    have h := doubleStarOneLeftRoot_sq hl1 (by norm_num : (-1 : ℝ) ^ 2 = 1)
    simpa [θm, sub_eq_add_neg] using h
  have hprod : θp * θm = Real.sqrt l := by
    have hsq : (θp * θm) ^ 2 = (Real.sqrt l) ^ 2 := by
      have hsq1 : (Real.sqrt ((l : ℝ) ^ 2 + 4)) ^ 2 = (l : ℝ) ^ 2 + 4 :=
        Real.sq_sqrt (by positivity)
      rw [mul_pow, hθp2, hθm2, Real.sq_sqrt (by positivity)]; linear_combination -hsq1 / 4
    exact (sq_eq_sq₀ (mul_nonneg hp_pos.le hm_pos.le) (Real.sqrt_nonneg _)).mp hsq
  have hirr_m : Irrational (Real.sqrt ((l : ℝ) ^ 2 + 4)) := by
    have hcast : ((l ^ 2 + 4 : ℕ) : ℝ) = (l : ℝ) ^ 2 + 4 := by push_cast; ring
    rw [← hcast]; exact irrational_sqrt_natCast_iff.mpr (not_isSquare_sq_add_four hl1)
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at hc
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl,
    Sum.elim_inr, ↓reduceIte, Bool.false_eq_true, Rat.smul_def, mul_one] at hc
  set a : ℚ := c (.inl ()); set b : ℚ := c (.inr true); set d : ℚ := c (.inr false)
  have hc' : (a : ℝ) + (b : ℝ) * θp + (d : ℝ) * θm = 0 := by
    dsimp only [a, b, d, θp, θm] at hc ⊢; linarith
  have hsq1 : ((b : ℝ) ^ 2 - (d : ℝ) ^ 2) / 2 * Real.sqrt ((l : ℝ) ^ 2 + 4) +
      2 * (b : ℝ) * (d : ℝ) * Real.sqrt l =
      (a : ℝ) ^ 2 - ((b : ℝ) ^ 2 + (d : ℝ) ^ 2) * ((l : ℝ) + 2) / 2 := by
    have hbc : ((b : ℝ) * θp + (d : ℝ) * θm) ^ 2 = (-(a : ℝ)) ^ 2 := by congr 1; linarith
    rw [add_sq', mul_pow, mul_pow, hθp2, hθm2] at hbc
    have hcross : 2 * ((b : ℝ) * θp) * ((d : ℝ) * θm) = 2 * (b : ℝ) * (d : ℝ) * Real.sqrt l := by
      rw [← hprod]; ring
    linarith
  have hb0 : b = 0 := by
    by_contra hb_ne
    have hd0 : d ≠ 0 := by
      intro hd_eq; rw [hd_eq, Rat.cast_zero, zero_mul, add_zero] at hc'
      have hb' : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb_ne
      have hθp_rat : θp = -(a : ℝ) / (b : ℝ) := by field_simp [hb']; linarith
      refine hirr_m ⟨2 * (-a / b) ^ 2 - ((l : ℚ) + 2), ?_⟩
      push_cast; rw [hθp_rat] at hθp2; linarith
    let p : ℚ := (b ^ 2 - d ^ 2) / 2; let q : ℚ := 2 * b * d
    let r : ℚ := a ^ 2 - (b ^ 2 + d ^ 2) * ((l : ℚ) + 2) / 2
    have hsq1' : (p : ℝ) * Real.sqrt ((l : ℝ) ^ 2 + 4) + (q : ℝ) * Real.sqrt l = (r : ℝ) := by
      dsimp [p, q, r]; push_cast; linarith
    have hsq2 : ((p : ℝ) * Real.sqrt ((l : ℝ) ^ 2 + 4)) ^ 2 =
        ((r : ℝ) - (q : ℝ) * Real.sqrt l) ^ 2 := by congr 1; linarith
    rw [mul_pow, Real.sq_sqrt (by positivity), sub_sq, mul_pow, Real.sq_sqrt (by positivity)]
      at hsq2
    by_cases hr0 : r = 0
    · rw [hr0, Rat.cast_zero] at hsq2; ring_nf at hsq2
      have hident : (((b ^ 2 + d ^ 2) : ℚ) : ℝ) ^ 2 * ((l : ℝ) ^ 2 + 4) =
          (2 * (b : ℝ) * (d : ℝ) * ((l : ℝ) + 2)) ^ 2 := by
        have hpq : ((b : ℝ) ^ 2 - (d : ℝ) ^ 2) ^ 2 * ((l : ℝ) ^ 2 + 4) =
            16 * (b : ℝ) ^ 2 * (d : ℝ) ^ 2 * (l : ℝ) := by
          dsimp [p, q] at hsq2; push_cast at hsq2; linarith
        push_cast; linarith
      have hbd_pos : (0 : ℝ) < ((b ^ 2 + d ^ 2 : ℚ) : ℝ) := by
        push_cast; have hb' : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb_ne; positivity
      refine hirr_m ⟨|2 * b * d * ((l : ℚ) + 2) / (b ^ 2 + d ^ 2)|, ?_⟩
      rw [Rat.cast_abs, Rat.cast_div, abs_div, abs_of_pos hbd_pos, div_eq_iff hbd_pos.ne']
      have hmul_sq : (Real.sqrt ((l : ℝ) ^ 2 + 4) * ((b ^ 2 + d ^ 2 : ℚ) : ℝ)) ^ 2 =
          (|((2 * b * d * ((l : ℚ) + 2) : ℚ) : ℝ)|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
        push_cast at hident ⊢; linarith
      exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp hmul_sq.symm
    · have hq0 : (q : ℝ) ≠ 0 := by
        dsimp [q]; push_cast
        exact mul_ne_zero (mul_ne_zero two_ne_zero (Rat.cast_ne_zero.mpr hb_ne))
          (Rat.cast_ne_zero.mpr hd0)
      have hr0' : (r : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr0
      have hlsq : IsSquare l := by
        by_contra hnl
        refine (irrational_sqrt_natCast_iff.mpr hnl)
          ⟨(r ^ 2 + q ^ 2 * (l : ℚ) - p ^ 2 * ((l : ℚ) ^ 2 + 4)) / (2 * r * q), ?_⟩
        push_cast; field_simp [hr0', hq0]; linarith
      obtain ⟨t, ht⟩ := hlsq
      have ht2 : 2 ≤ t := by nlinarith
      have hst : Real.sqrt l = (t : ℝ) := by
        rw [ht, Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg t)]
      have hp0 : p = 0 := by
        by_contra hp_ne; have hp' : (p : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hp_ne
        refine hirr_m ⟨(r - q * (t : ℚ)) / p, ?_⟩
        push_cast; rw [← hst]; field_simp [hp']; linarith
      have hbd_eq : b = d ∨ b = -d := by
        have hdiff : (b - d) * (b + d) = 0 := by dsimp [p] at hp0; linarith
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      rcases hbd_eq with hbd | hbd
      · have hsq3 : (θp + θm) ^ 2 = (((t + 1) ^ 2 + 1 : ℕ) : ℝ) := by
          rw [add_sq', mul_assoc, hθp2, hθm2, hprod, hst, ht]; push_cast; ring
        refine (irrational_sqrt_sq_add_one (by omega : 1 ≤ t + 1)) ⟨-a / d, ?_⟩
        rw [← hsq3, Real.sqrt_sq (by linarith)]
        push_cast; have hd' : (d : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hd0
        rw [hbd] at hc'; field_simp [hd']; linear_combination -hc'
      · have hsq3 : (θp - θm) ^ 2 = (((t - 1) ^ 2 + 1 : ℕ) : ℝ) := by
          rw [sub_sq, mul_assoc, hθp2, hθm2, hprod, hst, ht]
          have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - (1 : ℕ) :=
            Nat.cast_sub (show 1 ≤ t by omega)
          push_cast; rw [ht1]; ring
        refine (irrational_sqrt_sq_add_one (by omega : 1 ≤ t - 1)) ⟨a / d, ?_⟩
        have hle : θm ^ 2 ≤ θp ^ 2 := by
          rw [hθp2, hθm2]; linarith [Real.sqrt_nonneg ((l : ℝ) ^ 2 + 4)]
        rw [← hsq3, Real.sqrt_sq (by nlinarith)]
        push_cast; have hd' : (d : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hd0
        rw [hbd] at hc'; push_cast at hc'; field_simp [hd']; linear_combination hc'
  have hd0 : d = 0 := by
    rw [hb0, Rat.cast_zero, zero_mul, add_zero] at hc'; by_contra hd_ne
    have hd' : (d : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hd_ne
    have hθm_rat : θm = -(a : ℝ) / (d : ℝ) := by field_simp [hd']; linarith
    refine hirr_m ⟨(l : ℚ) + 2 - 2 * (-a / d) ^ 2, ?_⟩
    push_cast; rw [hθm_rat] at hθm2; linarith
  have ha0 : a = 0 := by
    rw [hb0, hd0, Rat.cast_zero, zero_mul, zero_mul, add_zero, add_zero] at hc'
    exact Rat.cast_eq_zero.mp hc'
  intro i; rcases i with ⟨⟩ | (_ | _) <;> assumption

private lemma eigenvalueSupport_doubleStar_one_left_subset {l : ℕ} (hl : 1 ≤ l)
    {z : Option (Fin 1) ⊕ Option (Fin l)}
    (hz : z = .inl none ∨ z = .inr none ∨ z = .inl (some 0)) :
    (SimpleGraph.doubleStar 1 l).eigenvalueSupport z ⊆
      {doubleStarOneLeftRoot l 1, doubleStarOneLeftRoot l (-1),
       -doubleStarOneLeftRoot l 1, -doubleStarOneLeftRoot l (-1)} := by
  intro μ hμ
  set y := (SimpleGraph.doubleStar 1 l).spectralProj μ *ᵥ Pi.single z 1
  have hyz : y z ≠ 0 := by
    simpa [y, Matrix.mulVec_single_one] using
      ((SimpleGraph.doubleStar 1 l).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero z μ).mp hμ
  obtain ⟨hu, hv, hw', hx⟩ := (doubleStar_adjMatrix_mulVec_eq_iff 1 l μ y).mp
    (spectralProj_mulVec_single_eigenvector (SimpleGraph.doubleStar 1 l) μ z)
  have hw := hw' 0
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hu
  have hμ0 : μ ≠ 0 := by
    rintro rfl; rw [zero_mul] at hw
    have hv0 : y (.inr none) = 0 := by have h0 := hx ⟨0, by omega⟩; rwa [zero_mul] at h0
    have hw0 : y (.inl (some 0)) = 0 := by linarith
    rcases hz with hz0 | hz1 | hz2
    · subst hz0; exact hyz hw
    · subst hz1; exact hyz hv0
    · subst hz2; exact hyz hw0
  have hyw0 : y (.inl (some 0)) ≠ 0 := by
    intro h0; have hu0 : y (.inl none) = 0 := by rw [hw, h0, mul_zero]
    have hv0 : y (.inr none) = 0 := by rw [h0, hu0, mul_zero, add_zero] at hu; exact hu
    rcases hz with hz0 | hz1 | hz2
    · subst hz0; exact hyz hu0
    · subst hz1; exact hyz hv0
    · subst hz2; exact hyz h0
  have hpoly : μ ^ 4 - ((l : ℝ) + 2) * μ ^ 2 + (l : ℝ) = 0 := by
    have hv_eq : y (.inr none) = (μ ^ 2 - 1) * y (.inl (some 0)) := by rw [hw] at hu; linarith
    have hsum_x : μ * ∑ j : Fin l, y (.inr (some j)) = (l : ℝ) * y (.inr none) := by
      rw [Finset.mul_sum]; simp_rw [← hx]; simp
    have hv_mul : μ * y (.inl none) + (l : ℝ) * y (.inr none) = μ ^ 2 * y (.inr none) := by
      have := congrArg (μ * ·) hv; rw [mul_add] at this; linarith
    rw [hw, hv_eq] at hv_mul
    have hfac : (μ ^ 4 - ((l : ℝ) + 2) * μ ^ 2 + (l : ℝ)) * y (.inl (some 0)) = 0 := by
      linear_combination -hv_mul
    exact (mul_eq_zero.mp hfac).resolve_right hyw0
  have hdisc : (2 * μ ^ 2 - ((l : ℝ) + 2)) ^ 2 = (Real.sqrt ((l : ℝ) ^ 2 + 4)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; linear_combination 4 * hpoly
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdisc with hpos | hneg
  · have h1 : μ ^ 2 = (doubleStarOneLeftRoot l 1) ^ 2 := by
      rw [doubleStarOneLeftRoot_sq hl (by norm_num : (1 : ℝ) ^ 2 = 1)]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> simp [h]
  · have h1 : μ ^ 2 = (doubleStarOneLeftRoot l (-1)) ^ 2 := by
      rw [doubleStarOneLeftRoot_sq hl (by norm_num : (-1 : ℝ) ^ 2 = 1)]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> simp [h]

/-- **Theorem 11(2), first part**: When `k = 1` and `1 ≤ l`, PGST occurs between
`(0, u)` and `(1, u)`, between `(0, v)` and `(1, v)`, and between `(0, w)` and `(1, w)` in
`blowUp 2 (SimpleGraph.doubleStar 1 l)`, where `u = Sum.inl none`, `v = Sum.inr none`, and
`w = Sum.inl (some 0)`. -/
theorem hasPrettyGoodStateTransfer_blowUp_two_doubleStar_one_left {l : ℕ} (hl : 1 ≤ l) :
    (blowUp 2 (SimpleGraph.doubleStar 1 l)).HasPrettyGoodStateTransfer
      (0, Sum.inl none) (1, Sum.inl none) ∧
    (blowUp 2 (SimpleGraph.doubleStar 1 l)).HasPrettyGoodStateTransfer
      (0, Sum.inr none) (1, Sum.inr none) ∧
    (blowUp 2 (SimpleGraph.doubleStar 1 l)).HasPrettyGoodStateTransfer
      (0, Sum.inl (some 0)) (1, Sum.inl (some 0)) := by
  by_cases hl1 : l = 1
  · subst hl1
    let θ₀ : ℝ := (1 + Real.sqrt 5) / 2
    have hli : LinearIndependent ℚ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ θ₀)) := by
      refine linearIndependent_one_singleton ?_
      have hirr5 : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
      rintro ⟨q, hq⟩
      exact hirr5 ⟨2 * q - 1, by push_cast; dsimp [θ₀] at hq; linarith⟩
    have happrox : ∀ k : ℕ, ∃ (q p : ℤ),
        |(q : ℝ) * θ₀ - (p : ℝ) - 1 / 2| < 1 / (2 * Real.pi * ((k : ℝ) + 1)) := fun k ↦ by
      have hpos : 0 < 1 / (2 * Real.pi * ((k : ℝ) + 1)) := by positivity
      obtain ⟨q, p, hqp⟩ := kronecker_approx_of_linearIndependent (fun _ : Unit ↦ θ₀)
        (fun _ : Unit ↦ (1 : ℝ) / 2) hli hpos
      exact ⟨q, p (), hqp ()⟩
    choose q p hqp using happrox
    let τ : ℕ → ℝ := fun k ↦ Real.pi * (q k : ℝ)
    have h5eq : Real.sqrt ((1 : ℝ) ^ 2 + 4) = Real.sqrt 5 := by norm_num
    have hθp_eq : doubleStarOneLeftRoot 1 1 = θ₀ := by
      have hsq : (doubleStarOneLeftRoot 1 1) ^ 2 = θ₀ ^ 2 := by
        rw [doubleStarOneLeftRoot_sq le_rfl (by norm_num : (1 : ℝ) ^ 2 = 1)]; norm_num [h5eq, θ₀]
        have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num); linear_combination -h5 / 4
      nlinarith [(doubleStarOneLeftRoot_pos le_rfl (by norm_num : (1 : ℝ) ^ 2 = 1)).le,
        show (0 : ℝ) ≤ θ₀ by dsimp [θ₀]; positivity]
    have hθm_eq : doubleStarOneLeftRoot 1 (-1) = θ₀ - 1 := by
      have h1lt : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hsq : (doubleStarOneLeftRoot 1 (-1)) ^ 2 = (θ₀ - 1) ^ 2 := by
        rw [doubleStarOneLeftRoot_sq le_rfl (by norm_num : (-1 : ℝ) ^ 2 = 1)]; norm_num [h5eq, θ₀]
        have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num); linear_combination -h5 / 4
      nlinarith [(doubleStarOneLeftRoot_pos le_rfl (by norm_num : (-1 : ℝ) ^ 2 = 1)).le,
        show (0 : ℝ) ≤ θ₀ - 1 by dsimp [θ₀]; linarith]
    have htend0 := tendsto_exp_of_approx (θ := θ₀) (τ := τ) (p := p)
      (r := fun k ↦ (q k : ℝ) * θ₀ - (p k : ℝ) - 1 / 2)
      (fun k ↦ by dsimp [τ]; push_cast; ring) hqp
    have htend1 := tendsto_exp_sub_one_of_tendsto_exp htend0
    have hall : ∀ z : Option (Fin 1) ⊕ Option (Fin 1),
        (z = .inl none ∨ z = .inr none ∨ z = .inl (some 0)) →
        (blowUp 2 (SimpleGraph.doubleStar 1 1)).HasPrettyGoodStateTransfer (0, z) (1, z) := by
      intro z hz
      refine hasPrettyGoodStateTransfer_blowUp_two_of_tendsto
        (SimpleGraph.doubleStar 1 1) z τ fun μ hμ ↦ ?_
      have hsub := eigenvalueSupport_doubleStar_one_left_subset le_rfl hz hμ
      simp only [Finset.mem_insert, Finset.mem_singleton, hθp_eq, hθm_eq] at hsub
      rcases hsub with rfl | rfl | rfl | rfl
      · exact htend0
      · exact htend1
      · exact tendsto_exp_neg_of_tendsto_exp htend0
      · exact tendsto_exp_neg_of_tendsto_exp htend1
    exact ⟨hall _ (Or.inl rfl), hall _ (Or.inr (Or.inl rfl)), hall _ (Or.inr (Or.inr rfl))⟩
  · have hli := doubleStarOneLeft_linearIndependent (by omega : 2 ≤ l)
    let θ : Bool → ℝ := fun b ↦ doubleStarOneLeftRoot l (if b then 1 else -1)
    have hall : ∀ z : Option (Fin 1) ⊕ Option (Fin l),
        (z = .inl none ∨ z = .inr none ∨ z = .inl (some 0)) →
        (blowUp 2 (SimpleGraph.doubleStar 1 l)).HasPrettyGoodStateTransfer (0, z) (1, z) := by
      intro z hz
      refine hasPrettyGoodStateTransfer_blowUp_two_of_linearIndependent
        (SimpleGraph.doubleStar 1 l) z θ hli fun μ hμ ↦ ?_
      have hsub := eigenvalueSupport_doubleStar_one_left_subset hl hz hμ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with rfl | rfl | rfl | rfl
      · exact ⟨true, Or.inl rfl⟩
      · exact ⟨false, Or.inl rfl⟩
      · exact ⟨true, Or.inr rfl⟩
      · exact ⟨false, Or.inr rfl⟩
    exact ⟨hall _ (Or.inl rfl), hall _ (Or.inr (Or.inl rfl)), hall _ (Or.inr (Or.inr rfl))⟩

/-- **Theorem 11(2), second part**: In `blowUp 2 (SimpleGraph.doubleStar 1 l)`
(`1 ≤ l`), PGST occurs between `(0, x)` and `(1, x)` for `x = Sum.inr (some j)` iff `l = 1`. -/
theorem hasPrettyGoodStateTransfer_blowUp_two_doubleStar_one_left_right_iff {l : ℕ} (hl : 1 ≤ l)
    (j : Fin l) :
    (blowUp 2 (SimpleGraph.doubleStar 1 l)).HasPrettyGoodStateTransfer
      (0, Sum.inr (some j)) (1, Sum.inr (some j)) ↔ l = 1 := by
  let blowIso :
      blowUp 2 (SimpleGraph.doubleStar 1 l) ≃g blowUp 2 (SimpleGraph.doubleStar l 1) :=
    { toFun := fun p ↦ (p.1, doubleStarCommIso 1 l p.2)
      invFun := fun p ↦ (p.1, (doubleStarCommIso 1 l).symm p.2)
      left_inv := fun p ↦ Prod.ext rfl ((doubleStarCommIso 1 l).left_inv p.2)
      right_inv := fun p ↦ Prod.ext rfl ((doubleStarCommIso 1 l).right_inv p.2)
      map_rel_iff' := by intro p q; exact (doubleStarCommIso 1 l).map_rel_iff }
  constructor
  · intro hpgst; by_contra hl1
    exact hasPrettyGoodStateTransfer_blowUp_two_doubleStar_pendant_left (by omega : 2 ≤ l) j _
      ((blowIso.hasPrettyGoodStateTransfer_iff _ _).mpr hpgst)
  · rintro rfl; fin_cases j
    exact (blowIso.hasPrettyGoodStateTransfer_iff (0, Sum.inr (some 0))
      (1, Sum.inr (some 0))).mp
      (hasPrettyGoodStateTransfer_blowUp_two_doubleStar_one_left le_rfl).2.2

/-- **Theorem 11(3), eigenvalue support**: For `1 ≤ k`, the eigenvalue support
of the center `Sum.inl none` in `SimpleGraph.doubleStar k k` is
`{(1 ± √(4k + 1))/2, -(1 ± √(4k + 1))/2}`. -/
theorem eigenvalueSupport_doubleStar_diag_center {k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.doubleStar k k).eigenvalueSupport (Sum.inl none) =
      {(1 + Real.sqrt (4 * (k : ℝ) + 1)) / 2,
       (1 - Real.sqrt (4 * (k : ℝ) + 1)) / 2,
       -((1 + Real.sqrt (4 * (k : ℝ) + 1)) / 2),
       -((1 - Real.sqrt (4 * (k : ℝ) + 1)) / 2)} := by
  let D : ℝ := Real.sqrt (4 * (k : ℝ) + 1)
  have hD2 : D ^ 2 = 4 * (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  refine le_antisymm ?_ ?_
  · intro μ hμ
    set y := (SimpleGraph.doubleStar k k).spectralProj μ *ᵥ Pi.single (Sum.inl none) 1
    have hyu : y (.inl none) ≠ 0 := by
      simpa [y, Matrix.mulVec_single_one] using
        ((SimpleGraph.doubleStar k k).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero
          (.inl none) μ).mp hμ
    obtain ⟨hu, hv, hw, hx⟩ := (doubleStar_adjMatrix_mulVec_eq_iff k k μ y).mp
      (spectralProj_mulVec_single_eigenvector (SimpleGraph.doubleStar k k) μ (.inl none))
    have hsum_w : μ * ∑ i : Fin k, y (.inl (some i)) = (k : ℝ) * y (.inl none) := by
      rw [Finset.mul_sum]; simp_rw [← hw]; simp
    have hsum_x : μ * ∑ j : Fin k, y (.inr (some j)) = (k : ℝ) * y (.inr none) := by
      rw [Finset.mul_sum]; simp_rw [← hx]; simp
    have hu' := congrArg (μ * ·) hu; rw [mul_add] at hu'
    have hv' := congrArg (μ * ·) hv; rw [mul_add] at hv'
    have h1 : (μ ^ 2 - μ - (k : ℝ)) * (y (.inl none) + y (.inr none)) = 0 := by
      linear_combination -hu' - hv' + hsum_w + hsum_x
    have h2 : (μ ^ 2 + μ - (k : ℝ)) * (y (.inl none) - y (.inr none)) = 0 := by
      linear_combination -hu' + hv' + hsum_w - hsum_x
    have hquad : μ ^ 2 - μ - (k : ℝ) = 0 ∨ μ ^ 2 + μ - (k : ℝ) = 0 := by
      by_contra hboth; push Not at hboth
      have hadd0 := (mul_eq_zero.mp h1).resolve_left hboth.1
      have hsub0 := (mul_eq_zero.mp h2).resolve_left hboth.2
      exact hyu (by linarith)
    rcases hquad with hq1 | hq2
    · have hdisc : (2 * μ - 1) ^ 2 = D ^ 2 := by linear_combination 4 * hq1 - hD2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdisc with h | h
      · simp only [Finset.mem_insert, Finset.mem_singleton]; left; dsimp [D] at h; linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton]; right; left; dsimp [D] at h; linarith
    · have hdisc : (2 * μ + 1) ^ 2 = D ^ 2 := by linear_combination 4 * hq2 - hD2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdisc with h | h
      · simp only [Finset.mem_insert, Finset.mem_singleton]; right; right; right
        dsimp [D] at h; linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton]; right; right; left
        dsimp [D] at h; linarith
  · intro μ hμ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
    have heig : ∀ (s : ℝ), s ^ 2 = 1 → μ ^ 2 - s * μ - (k : ℝ) = 0 →
        μ ∈ (SimpleGraph.doubleStar k k).eigenvalueSupport (.inl none) := by
      intro s hs hquad
      let z : Option (Fin k) ⊕ Option (Fin k) → ℝ := fun x ↦ match x with
        | .inl none => μ | .inr none => s * μ | .inl (some _) => 1 | .inr (some _) => s
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      have hμ0 : μ ≠ 0 := by
        rintro rfl
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self,
          zero_sub, neg_eq_zero, Nat.cast_eq_zero] at hquad
        omega
      refine mem_eigenvalueSupport_of_eigenvector_apply_ne_zero
        (SimpleGraph.doubleStar k k) (z := z) ?_ hμ0
      rw [doubleStar_adjMatrix_mulVec_eq_iff]
      refine ⟨?_, ?_, fun _ ↦ by simp [z], fun _ ↦ by simp [z, mul_comm]⟩
      · simp only [z, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        linarith
      · simp only [z, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linear_combination -s * hquad - μ * hs
    rcases hμ with rfl | rfl | rfl | rfl
    · refine heig 1 (by norm_num) ?_; dsimp [D] at hD2; linear_combination hD2 / 4
    · refine heig 1 (by norm_num) ?_; dsimp [D] at hD2; linear_combination hD2 / 4
    · refine heig (-1) (by norm_num) ?_; dsimp [D] at hD2; linear_combination hD2 / 4
    · refine heig (-1) (by norm_num) ?_; dsimp [D] at hD2; linear_combination hD2 / 4

/-- **Theorem 11(3)**: For `1 ≤ k`, PGST occurs between `(0, Sum.inl none)` and
`(1, Sum.inl none)` in `blowUp 2 (SimpleGraph.doubleStar k k)` iff `4 * k + 1` is not a square. -/
theorem hasPrettyGoodStateTransfer_blowUp_two_doubleStar_diag_iff {k : ℕ} (hk : 1 ≤ k) :
    (blowUp 2 (SimpleGraph.doubleStar k k)).HasPrettyGoodStateTransfer
      (0, Sum.inl none) (1, Sum.inl none) ↔ ¬ IsSquare (4 * k + 1) := by
  have hsupp := eigenvalueSupport_doubleStar_diag_center hk
  constructor
  · intro hpgst hsq
    obtain ⟨r, hr⟩ := hsq
    have hr_odd : Odd r := by
      rw [← Nat.not_even_iff_odd]; rintro ⟨m, hm⟩; rw [hm] at hr; ring_nf at hr; omega
    obtain ⟨m, rfl⟩ := hr_odd
    have hm1 : 1 ≤ m := by
      by_contra hm0; push Not at hm0; interval_cases m; simp at hr; omega
    have hD : Real.sqrt (4 * (k : ℝ) + 1) = ((2 * m + 1 : ℕ) : ℝ) := by
      have hcast : ((4 * k + 1 : ℕ) : ℝ) = 4 * (k : ℝ) + 1 := by push_cast; ring
      rw [← hcast, hr, Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
    have h0 : (0 : ℝ) ∉ (SimpleGraph.doubleStar k k).eigenvalueSupport (Sum.inl none) := by
      rw [hsupp, hD]; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    obtain ⟨τ, htend⟩ :=
      tendsto_exp_of_hasPrettyGoodStateTransfer_blowUp_two (SimpleGraph.doubleStar k k) h0 hpgst
    have hm1_mem :
        ((m + 1 : ℕ) : ℝ) ∈ (SimpleGraph.doubleStar k k).eigenvalueSupport (Sum.inl none) := by
      rw [hsupp, hD]; simp only [Finset.mem_insert, Finset.mem_singleton]; left; push_cast; ring
    have hm_mem :
        (m : ℝ) ∈ (SimpleGraph.doubleStar k k).eigenvalueSupport (Sum.inl none) := by
      rw [hsupp, hD]; simp only [Finset.mem_insert, Finset.mem_singleton]
      right; right; right; push_cast; ring
    have hz1 := htend ((m + 1 : ℕ) : ℝ) hm1_mem; have hz0 := htend (m : ℝ) hm_mem
    have hpow1 := hz0.pow (m + 1); have hpow2 := hz1.pow m
    have heq : (fun n ↦ Complex.exp (Complex.I * 2 * ((m : ℝ) : ℂ) * (τ n : ℂ)) ^ (m + 1)) =
        (fun n ↦ Complex.exp (Complex.I * 2 * (((m + 1 : ℕ) : ℝ) : ℂ) * (τ n : ℂ)) ^ m) := by
      ext n; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hlim_eq : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ m := tendsto_nhds_unique hpow1 (heq ▸ hpow2)
    have : (-1 : ℂ) = 1 := mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1 : ℂ) ≠ 0))
      (by simpa [pow_succ] using hlim_eq)
    norm_num at this
  · intro hnsq
    have hirrD : Irrational (Real.sqrt (4 * (k : ℝ) + 1)) := by
      have hcast : ((4 * k + 1 : ℕ) : ℝ) = 4 * (k : ℝ) + 1 := by push_cast; ring
      rw [← hcast]; exact irrational_sqrt_natCast_iff.mpr hnsq
    let θ₀ : ℝ := (1 + Real.sqrt (4 * (k : ℝ) + 1)) / 2
    have hli : LinearIndependent ℚ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ θ₀)) := by
      refine linearIndependent_one_singleton ?_
      rintro ⟨q, hq⟩
      exact hirrD ⟨2 * q - 1, by push_cast; dsimp [θ₀] at hq; linarith⟩
    have happrox : ∀ n : ℕ, ∃ (q p : ℤ),
        |(q : ℝ) * θ₀ - (p : ℝ) - 1 / 2| < 1 / (2 * Real.pi * ((n : ℝ) + 1)) := fun n ↦ by
      have hpos : 0 < 1 / (2 * Real.pi * ((n : ℝ) + 1)) := by positivity
      obtain ⟨q, p, hqp⟩ := kronecker_approx_of_linearIndependent (fun _ : Unit ↦ θ₀)
        (fun _ : Unit ↦ (1 : ℝ) / 2) hli hpos
      exact ⟨q, p (), hqp ()⟩
    choose q p hqp using happrox
    let τ : ℕ → ℝ := fun n ↦ Real.pi * (q n : ℝ)
    have htend0 := tendsto_exp_of_approx (θ := θ₀) (τ := τ) (p := p)
      (r := fun n ↦ (q n : ℝ) * θ₀ - (p n : ℝ) - 1 / 2)
      (fun n ↦ by dsimp [τ]; push_cast; ring) hqp
    have htend1 := tendsto_exp_sub_one_of_tendsto_exp htend0
    refine hasPrettyGoodStateTransfer_blowUp_two_of_tendsto
      (SimpleGraph.doubleStar k k) (.inl none) τ fun μ hμ ↦ ?_
    rw [hsupp] at hμ; simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
    have heq2 : (1 - Real.sqrt (4 * (k : ℝ) + 1)) / 2 = -(θ₀ - 1) := by dsimp [θ₀]; ring
    have heq4 : -((1 - Real.sqrt (4 * (k : ℝ) + 1)) / 2) = θ₀ - 1 := by dsimp [θ₀]; ring
    rcases hμ with rfl | rfl | rfl | rfl
    · exact htend0
    · rw [heq2]; exact tendsto_exp_neg_of_tendsto_exp htend1
    · exact tendsto_exp_neg_of_tendsto_exp htend0
    · rw [heq4]; exact htend1

/-- **Theorem 11(4)**: If `1 ≤ k`, `k ≠ l`, and the positive eigenvalues of
`SimpleGraph.doubleStar k l` are linearly independent over `ℚ`, then PGST occurs between
`(0, Sum.inl none)` and `(1, Sum.inl none)` in `blowUp 2 (SimpleGraph.doubleStar k l)`. -/
theorem hasPrettyGoodStateTransfer_blowUp_two_doubleStar_of_linearIndependent {k l : ℕ}
    (hk : 1 ≤ k) (_hkl : k ≠ l)
    (hli : LinearIndependent ℚ
      (fun θ : {r ∈ (((SimpleGraph.doubleStar k l).adjMatrix ℝ).charpoly).roots.toFinset |
          0 < r} ↦ (θ : ℝ))) :
    (blowUp 2 (SimpleGraph.doubleStar k l)).HasPrettyGoodStateTransfer
      (0, Sum.inl none) (1, Sum.inl none) := by
  have h0 : (0 : ℝ) ∉ (SimpleGraph.doubleStar k l).eigenvalueSupport (Sum.inl none) := by
    refine not_mem_eigenvalueSupport_of_forall_eigenvector_eq_zero
      (SimpleGraph.doubleStar k l) fun z hz ↦ ?_
    obtain ⟨_, _, hw, _⟩ := (doubleStar_adjMatrix_mulVec_eq_iff k l 0 z).mp hz
    simpa using hw ⟨0, by omega⟩
  have hcol : (SimpleGraph.doubleStar k l).Colorable 2 := by
    refine ⟨⟨fun x ↦ match x with
      | .inl none => 0 | .inr none => 1 | .inl (some _) => 1 | .inr (some _) => 0, ?_⟩⟩
    intro a b hab
    rcases a with (_ | i) | (_ | j) <;> rcases b with (_ | i') | (_ | j') <;> simp_all
  refine hasPrettyGoodStateTransfer_blowUp_two_of_linearIndependent_pos
    (SimpleGraph.doubleStar k l) (.inl none)
    (fun θ : {r ∈ (((SimpleGraph.doubleStar k l).adjMatrix ℝ).charpoly).roots.toFinset |
        0 < r} ↦ (θ : ℝ))
    hli fun μ hμ ↦ ?_
  have hμ0 : μ ≠ 0 := fun h ↦ h0 (h ▸ hμ)
  rcases lt_trichotomy μ 0 with hneg | rfl | hpos
  · have hmem := (SimpleGraph.doubleStar k l).eigenvalueSupport_subset_roots (.inl none)
      ((hcol.neg_mem_eigenvalueSupport_iff (.inl none) μ).mpr hμ)
    exact ⟨⟨-μ, Finset.mem_filter.mpr ⟨hmem, neg_pos.mpr hneg⟩⟩, Or.inr (neg_neg μ).symm⟩
  · exact False.elim (hμ0 rfl)
  · have hmem := (SimpleGraph.doubleStar k l).eigenvalueSupport_subset_roots (.inl none) hμ
    exact ⟨⟨μ, Finset.mem_filter.mpr ⟨hmem, hpos⟩⟩, Or.inl rfl⟩

end DoubleStar

end Papers.arxiv_2308_13887
