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

public import PaperLib.Combinatorics.HereditaryGraph.SubdividedStar
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Papers.arxiv_2308_13887.Basic

import Mathlib.NumberTheory.Real.Irrational

/-!
# Periodicity and Pretty Good State Transfer on Blow-Ups of Subdivided Stars

This module formalizes the second half of Section 9 of Bikash Bhattacharjya, Hermie Monterde,
and Hiranmoy Pal, *Quantum walks on blow-up graphs* (`arXiv:2308.13887v1`), concerning
subdivided star graphs `SK_{1, m}` (represented by `SimpleGraph.uniformSubdividedStar m 2`),
Figure 2, Proposition 4, Corollary 2, Lemma 1,
Corollary 3, and Theorem 12, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_13887.subdividedStarPosSqrtVec`,
  `Papers.arxiv_2308_13887.subdividedStarNegSqrtVec`,
  `Papers.arxiv_2308_13887.subdividedStarZeroVec`,
  `Papers.arxiv_2308_13887.subdividedStarOneVec`,
  `Papers.arxiv_2308_13887.subdividedStarNegOneVec`: explicit eigenvectors of
  `uniformSubdividedStar m 2` (Figure 2 / `\label{fg3}`).
- `Papers.arxiv_2308_13887.count_roots_charpoly_subdividedStar`,
  `Papers.arxiv_2308_13887.roots_charpoly_subdividedStar`: Proposition 4,
  eigenvalue multiplicities and distinct eigenvalues of `uniformSubdividedStar m 2`.
- `Papers.arxiv_2308_13887.isPeriodicGraph_subdividedStar_iff`: Corollary 2, periodicity of
  `uniformSubdividedStar m 2` iff `m + 1` is a square.
- `Papers.arxiv_2308_13887.eigenvalueSupport_subdividedStar_center`: Lemma 1,
  eigenvalue support of the center of `uniformSubdividedStar m 2`.
- `Papers.arxiv_2308_13887.degree_subdividedStar_center`,
  `Papers.arxiv_2308_13887.degree_blowUp_subdividedStar_center`,
  `Papers.arxiv_2308_13887.isPeriodicAt_subdividedStar_center`,
  `Papers.arxiv_2308_13887.isPeriodicAt_blowUp_subdividedStar_center`: Corollary 3, degrees and
  periodicity at the center of `uniformSubdividedStar m 2` and
  `blowUp n (uniformSubdividedStar m 2)`.
- `Papers.arxiv_2308_13887.degree_subdividedStar_middle`,
  `Papers.arxiv_2308_13887.degree_blowUp_two_subdividedStar_middle`,
  `Papers.arxiv_2308_13887.areTwins_blowUp_two_subdividedStar_middle`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransferAt_blowUp_two_subdividedStar_middle`,
  `Papers.arxiv_2308_13887.hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_middle_iff`,
  `Papers.arxiv_2308_13887.not_hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_center`,
  `Papers.arxiv_2308_13887.not_hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_leaf`,
  `Papers.arxiv_2308_13887.hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_pair_iff`,
  `Papers.arxiv_2308_13887.areTwins_and_degree_four_of_hasPrettyGoodStateTransfer_...`
  (full name:
  `areTwins_and_degree_four_of_hasPrettyGoodStateTransfer_blowUp_two_subdividedStar`),
  `Papers.arxiv_2308_13887.not_hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_two_center`,
  `Papers.arxiv_2308_13887.hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_iff`:
  Theorem 12, full characterization of PGST and Case II PST in
  `blowUp 2 (uniformSubdividedStar m 2)`.

## Source correspondence

Corresponds to `arXiv_Version_2.tex` (`arXiv:2308.13887v1`),
Section 9 (Figure 2 / `\label{fg3}`, Proposition 4 / `\label{p6}`, Corollary 2,
Lemma 1 / `\label{sslm1}`, Corollary 3, and Theorem 12).

## Formalization Notes

In Theorem 12 (`arXiv_Version_2.tex` L553), the second sentence states that if
`blowUp 2 (uniformSubdividedStar m 2)` admits PGST then it occurs between every pair of twin
vertices of degree `4`. This holds for every twin pair `((0, some ⟨i, 0⟩), (1, some ⟨i, 0⟩))`
arising from a degree-`2` vertex of `uniformSubdividedStar m 2`, whereas at `m = 2` the twin
centers `(0, none)` and `(1, none)` also have degree `4` yet do not admit PGST because `0` lies
in the eigenvalue support of `none`
(`not_hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_two_center`).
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

private lemma sum_count_le_card (S : Finset ℝ) (M : Multiset ℝ) :
    ∑ θ ∈ S, M.count θ ≤ M.card := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
      simp only [Multiset.count_cons, Finset.sum_add_distrib, Multiset.card_cons]
      have hle : ∑ θ ∈ S, (if θ = x then 1 else 0) ≤ 1 := by
        by_cases hx : x ∈ S
        · rw [Finset.sum_eq_single x (fun θ _ hne ↦ by simp [hne]) (fun h ↦ (h hx).elim)]
          simp
        · rw [Finset.sum_eq_zero fun θ hθ ↦
            ite_eq_right_iff.mpr fun (h : θ = x) ↦ (hx (h ▸ hθ)).elim]
          exact Nat.zero_le 1
      omega

private lemma degree_blowUp {V : Type*} [Fintype V] {n : ℕ} [NeZero n]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : ZMod n) (u : V) :
    (blowUp n G).degree (j, u) = n * G.degree u := by
  classical
  have hnb : (blowUp n G).neighborFinset (j, u) = Finset.univ ×ˢ G.neighborFinset u := by
    ext ⟨m, v⟩; simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_product, Finset.card_univ, ZMod.card,
    card_neighborFinset_eq_degree]

private lemma areTwins_blowUp_of_ne {V : Type*} {n : ℕ} (G : SimpleGraph V)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) (u : V) :
    (blowUp n G).AreTwins (j₁, u) (j₂, u) :=
  ⟨fun h ↦ hne (congrArg Prod.fst h), fun w _ _ ↦ by simp⟩

end Helpers

/-! ### 2. Subdivided Star Graphs, Proposition 4, Corollaries 2–3, Lemma 1 & Theorem 12 -/

section SubdividedStar

/-- Explicit eigenvector of `uniformSubdividedStar m 2` for `+√(m + 1)`. -/
noncomputable def subdividedStarPosSqrtVec (m : ℕ) : Option (Σ _ : Fin m, Fin 2) → ℝ
  | none => (m : ℝ)
  | some ⟨_, j⟩ => if j.1 = 0 then Real.sqrt ((m : ℝ) + 1) else 1

/-- Explicit eigenvector of `uniformSubdividedStar m 2` for `-√(m + 1)`. -/
noncomputable def subdividedStarNegSqrtVec (m : ℕ) : Option (Σ _ : Fin m, Fin 2) → ℝ
  | none => (m : ℝ)
  | some ⟨_, j⟩ => if j.1 = 0 then -Real.sqrt ((m : ℝ) + 1) else 1

/-- Explicit eigenvector of `uniformSubdividedStar m 2` for `0`. -/
def subdividedStarZeroVec (m : ℕ) : Option (Σ _ : Fin m, Fin 2) → ℝ
  | none => -1
  | some ⟨_, j⟩ => if j.1 = 0 then 0 else 1

/-- **Figure 2**: Explicit basis eigenvectors of `uniformSubdividedStar m 2`
(`2 ≤ m`) for eigenvalue `1`, indexed by `k : Fin (m - 1)`. -/
def subdividedStarOneVec {m : ℕ} (_hm : 2 ≤ m) (k : Fin (m - 1)) :
    Option (Σ _ : Fin m, Fin 2) → ℝ
  | none => 0
  | some ⟨i, _⟩ => if i.1 = 0 then 1 else if i.1 = k.1 + 1 then -1 else 0

/-- **Figure 2**: Explicit basis eigenvectors of `uniformSubdividedStar m 2`
(`2 ≤ m`) for eigenvalue `-1`, indexed by `k : Fin (m - 1)`. -/
def subdividedStarNegOneVec {m : ℕ} (_hm : 2 ≤ m) (k : Fin (m - 1)) :
    Option (Σ _ : Fin m, Fin 2) → ℝ
  | none => 0
  | some ⟨i, j⟩ =>
      if j.1 = 0 then (if i.1 = 0 then -1 else if i.1 = k.1 + 1 then 1 else 0)
      else (if i.1 = 0 then 1 else if i.1 = k.1 + 1 then -1 else 0)

private lemma uniformSubdividedStar_two_adjMatrix_mulVec_eq_iff (m : ℕ) (θ : ℝ)
    (y : Option (Σ _ : Fin m, Fin 2) → ℝ) :
    (uniformSubdividedStar m 2).adjMatrix ℝ *ᵥ y = θ • y ↔
      (∑ i : Fin m, y (some ⟨i, 0⟩) = θ * y none) ∧
      (∀ i : Fin m, y none + y (some ⟨i, 1⟩) = θ * y (some ⟨i, 0⟩)) ∧
      (∀ i : Fin m, y (some ⟨i, 0⟩) = θ * y (some ⟨i, 1⟩)) := by
  have hu : ((uniformSubdividedStar m 2).adjMatrix ℝ *ᵥ y) none =
      ∑ i : Fin m, y (some ⟨i, 0⟩) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_option, Fintype.sum_sigma]
    simp [adjMatrix_apply]
  have hv : ∀ i : Fin m,
      ((uniformSubdividedStar m 2).adjMatrix ℝ *ᵥ y) (some ⟨i, 0⟩) =
        y none + y (some ⟨i, 1⟩) := by
    intro i
    rw [Matrix.mulVec, dotProduct,
      Fintype.sum_eq_add none (some ⟨i, 1⟩) (by simp) fun x hx ↦ ?_]
    · simp [adjMatrix_apply]
    · rcases x with _ | ⟨i', j'⟩
      · exact False.elim (hx.1 rfl)
      · fin_cases j'
        · simp [adjMatrix_apply]
        · by_cases hi : i' = i
          · subst hi; exact False.elim (hx.2 rfl)
          · simp [adjMatrix_apply, Ne.symm hi]
  have hw : ∀ i : Fin m,
      ((uniformSubdividedStar m 2).adjMatrix ℝ *ᵥ y) (some ⟨i, 1⟩) = y (some ⟨i, 0⟩) := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (some ⟨i, 0⟩)]
    · simp [adjMatrix_apply]
    · rintro (_ | ⟨i', j'⟩) hx
      · simp [adjMatrix_apply]
      · fin_cases j'
        · by_cases hi : i' = i
          · subst hi; exact False.elim (hx rfl)
          · simp [adjMatrix_apply, Ne.symm hi]
        · simp [adjMatrix_apply]
  constructor
  · intro h; refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have := congrFun h none; simp only [Pi.smul_apply, smul_eq_mul, hu] at this; exact this
    · have := congrFun h (some ⟨i, 0⟩)
      simp only [Pi.smul_apply, smul_eq_mul, hv] at this; exact this
    · have := congrFun h (some ⟨i, 1⟩)
      simp only [Pi.smul_apply, smul_eq_mul, hw] at this; exact this
  · rintro ⟨h1, h2, h3⟩; ext x; rcases x with _ | ⟨i, j⟩
    · simp [hu, h1]
    · fin_cases j
      · simp [hv, h2]
      · simp [hw, h3]

private lemma adjMatrix_mulVec_subdividedStarPosSqrtVec (m : ℕ) :
    (uniformSubdividedStar m 2).adjMatrix ℝ *ᵥ subdividedStarPosSqrtVec m =
      Real.sqrt ((m : ℝ) + 1) • subdividedStarPosSqrtVec m := by
  rw [uniformSubdividedStar_two_adjMatrix_mulVec_eq_iff]
  have hsq : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  refine ⟨by simp [subdividedStarPosSqrtVec, mul_comm], fun _ ↦ ?_,
    fun _ ↦ by simp [subdividedStarPosSqrtVec]⟩
  simp only [subdividedStarPosSqrtVec, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
  linarith

private lemma adjMatrix_mulVec_subdividedStarNegSqrtVec (m : ℕ) :
    (uniformSubdividedStar m 2).adjMatrix ℝ *ᵥ subdividedStarNegSqrtVec m =
      (-Real.sqrt ((m : ℝ) + 1)) • subdividedStarNegSqrtVec m := by
  rw [uniformSubdividedStar_two_adjMatrix_mulVec_eq_iff]
  have hsq : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  refine ⟨by simp [subdividedStarNegSqrtVec, mul_comm], fun _ ↦ ?_,
    fun _ ↦ by simp [subdividedStarNegSqrtVec]⟩
  simp only [subdividedStarNegSqrtVec, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
  linarith

private lemma adjMatrix_mulVec_subdividedStarZeroVec (m : ℕ) :
    (uniformSubdividedStar m 2).adjMatrix ℝ *ᵥ subdividedStarZeroVec m =
      (0 : ℝ) • subdividedStarZeroVec m := by
  rw [uniformSubdividedStar_two_adjMatrix_mulVec_eq_iff]
  refine ⟨by simp [subdividedStarZeroVec], fun _ ↦ by simp [subdividedStarZeroVec],
    fun _ ↦ by simp [subdividedStarZeroVec]⟩

private lemma adjMatrix_mulVec_subdividedStarOneVec {m : ℕ} (hm : 2 ≤ m) (k : Fin (m - 1)) :
    (uniformSubdividedStar m 2).adjMatrix ℝ *ᵥ subdividedStarOneVec hm k =
      (1 : ℝ) • subdividedStarOneVec hm k := by
  rw [uniformSubdividedStar_two_adjMatrix_mulVec_eq_iff]
  refine ⟨?_, fun _ ↦ by simp [subdividedStarOneVec], fun _ ↦ by simp [subdividedStarOneVec]⟩
  simp only [subdividedStarOneVec, mul_zero]
  let i₀ : Fin m := ⟨0, by omega⟩; let ik : Fin m := ⟨k.1 + 1, by omega⟩
  have hne : i₀ ≠ ik := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, ik] at this; omega
  rw [Finset.sum_eq_add i₀ ik hne (fun j _ hj ↦ by
    have h0 : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
    have hk' : j.1 ≠ k.1 + 1 := fun h ↦ hj.2 (Fin.ext h)
    simp [h0, hk']) (by simp) (by simp)]
  simp [i₀, ik]

private lemma adjMatrix_mulVec_subdividedStarNegOneVec {m : ℕ} (hm : 2 ≤ m) (k : Fin (m - 1)) :
    (uniformSubdividedStar m 2).adjMatrix ℝ *ᵥ subdividedStarNegOneVec hm k =
      (-1 : ℝ) • subdividedStarNegOneVec hm k := by
  rw [uniformSubdividedStar_two_adjMatrix_mulVec_eq_iff]
  refine ⟨?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp only [subdividedStarNegOneVec, Fin.val_zero, ↓reduceIte, mul_zero]
    let i₀ : Fin m := ⟨0, by omega⟩; let ik : Fin m := ⟨k.1 + 1, by omega⟩
    have hne : i₀ ≠ ik := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, ik] at this; omega
    rw [Finset.sum_eq_add i₀ ik hne (fun j _ hj ↦ by
      have h0 : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
      have hk' : j.1 ≠ k.1 + 1 := fun h ↦ hj.2 (Fin.ext h)
      simp [h0, hk']) (by simp) (by simp)]
    simp [i₀, ik]
  · simp only [subdividedStarNegOneVec, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
    split_ifs <;> ring
  · simp only [subdividedStarNegOneVec, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
    split_ifs <;> ring

private lemma linearIndependent_subdividedStarOneVec {m : ℕ} (hm : 2 ≤ m) :
    LinearIndependent ℝ (subdividedStarOneVec hm) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k₀
  have he := congrFun hc (some ⟨⟨k₀.1 + 1, by omega⟩, 0⟩)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, subdividedStarOneVec,
    Pi.zero_apply] at he
  rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by
    have hval : k₀.1 ≠ k.1 := Fin.val_ne_of_ne hne.symm
    simp [hval]) (fun h ↦ False.elim (h (Finset.mem_univ k₀)))] at he
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_neg, mul_one,
    neg_eq_zero] at he
  exact he

private lemma linearIndependent_subdividedStarNegOneVec {m : ℕ} (hm : 2 ≤ m) :
    LinearIndependent ℝ (subdividedStarNegOneVec hm) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k₀
  have he := congrFun hc (some ⟨⟨k₀.1 + 1, by omega⟩, 0⟩)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, subdividedStarNegOneVec,
    Fin.val_zero, ↓reduceIte, Pi.zero_apply] at he
  rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by
    have hval : k₀.1 ≠ k.1 := Fin.val_ne_of_ne hne.symm
    simp [hval]) (fun h ↦ False.elim (h (Finset.mem_univ k₀)))] at he
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_one] at he
  exact he

/-- **Proposition 4, eigenvalue multiplicities**: For `2 ≤ m`, the eigenvalues
`√(m + 1)`, `-√(m + 1)`, `0`, `1`, and `-1` of `uniformSubdividedStar m 2` have respective
multiplicities `1`, `1`, `1`, `m - 1`, and `m - 1`. -/
theorem count_roots_charpoly_subdividedStar {m : ℕ} (hm : 2 ≤ m) :
    ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count
      (Real.sqrt ((m : ℝ) + 1)) = 1 ∧
    ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count
      (-Real.sqrt ((m : ℝ) + 1)) = 1 ∧
    ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count 0 = 1 ∧
    ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count 1 = m - 1 ∧
    ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count (-1) = m - 1 := by
  let r : ℝ := Real.sqrt ((m : ℝ) + 1)
  have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hr1 : 1 < r := by dsimp [r]; rw [Real.lt_sqrt (by norm_num)]; linarith
  let S : Finset ℝ := {r, 1, 0, -1, -r}
  have hm_pos : 1 ≤ ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count r := by
    rw [← (uniformSubdividedStar m 2).spectrumMultiset_def,
      (uniformSubdividedStar m 2).count_spectrumMultiset_eq_eigenvalueMultiplicity,
      ← (uniformSubdividedStar m 2).finrank_eigenspace_eq_eigenvalueMultiplicity]
    let f : Unit → (uniformSubdividedStar m 2).eigenspace r := fun _ ↦
      ⟨subdividedStarPosSqrtVec m,
        ((uniformSubdividedStar m 2).mem_eigenspace_iff r _).mpr
          (adjMatrix_mulVec_subdividedStarPosSqrtVec m)⟩
    have hli : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]; intro c hc ⟨⟩
      have h0 := congrFun (congrArg Subtype.val hc) (some ⟨⟨0, by omega⟩, 1⟩)
      simpa [f, subdividedStarPosSqrtVec] using h0
    simpa using hli.fintype_card_le_finrank
  have hneg_r : 1 ≤ ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count (-r) := by
    rw [← (uniformSubdividedStar m 2).spectrumMultiset_def,
      (uniformSubdividedStar m 2).count_spectrumMultiset_eq_eigenvalueMultiplicity,
      ← (uniformSubdividedStar m 2).finrank_eigenspace_eq_eigenvalueMultiplicity]
    let f : Unit → (uniformSubdividedStar m 2).eigenspace (-r) := fun _ ↦
      ⟨subdividedStarNegSqrtVec m,
        ((uniformSubdividedStar m 2).mem_eigenspace_iff (-r) _).mpr
          (adjMatrix_mulVec_subdividedStarNegSqrtVec m)⟩
    have hli : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]; intro c hc ⟨⟩
      have h0 := congrFun (congrArg Subtype.val hc) (some ⟨⟨0, by omega⟩, 1⟩)
      simpa [f, subdividedStarNegSqrtVec] using h0
    simpa using hli.fintype_card_le_finrank
  have h0_mult : 1 ≤ ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count 0 := by
    rw [← (uniformSubdividedStar m 2).spectrumMultiset_def,
      (uniformSubdividedStar m 2).count_spectrumMultiset_eq_eigenvalueMultiplicity,
      ← (uniformSubdividedStar m 2).finrank_eigenspace_eq_eigenvalueMultiplicity]
    let f : Unit → (uniformSubdividedStar m 2).eigenspace 0 := fun _ ↦
      ⟨subdividedStarZeroVec m,
        ((uniformSubdividedStar m 2).mem_eigenspace_iff 0 _).mpr
          (adjMatrix_mulVec_subdividedStarZeroVec m)⟩
    have hli : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]; intro c hc ⟨⟩
      have h0 := congrFun (congrArg Subtype.val hc) none
      simpa [f, subdividedStarZeroVec] using h0
    simpa using hli.fintype_card_le_finrank
  have h1_mult : m - 1 ≤ ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count 1 := by
    rw [← (uniformSubdividedStar m 2).spectrumMultiset_def,
      (uniformSubdividedStar m 2).count_spectrumMultiset_eq_eigenvalueMultiplicity,
      ← (uniformSubdividedStar m 2).finrank_eigenspace_eq_eigenvalueMultiplicity]
    let f : Fin (m - 1) → (uniformSubdividedStar m 2).eigenspace 1 := fun k ↦
      ⟨subdividedStarOneVec hm k,
        ((uniformSubdividedStar m 2).mem_eigenspace_iff 1 _).mpr
          (adjMatrix_mulVec_subdividedStarOneVec hm k)⟩
    have hli : LinearIndependent ℝ (Submodule.subtype _ ∘ f) :=
      linearIndependent_subdividedStarOneVec hm
    simpa using
      (hli.of_comp ((uniformSubdividedStar m 2).eigenspace 1).subtype).fintype_card_le_finrank
  have hneg1_mult :
      m - 1 ≤ ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count (-1) := by
    rw [← (uniformSubdividedStar m 2).spectrumMultiset_def,
      (uniformSubdividedStar m 2).count_spectrumMultiset_eq_eigenvalueMultiplicity,
      ← (uniformSubdividedStar m 2).finrank_eigenspace_eq_eigenvalueMultiplicity]
    let f : Fin (m - 1) → (uniformSubdividedStar m 2).eigenspace (-1) := fun k ↦
      ⟨subdividedStarNegOneVec hm k,
        ((uniformSubdividedStar m 2).mem_eigenspace_iff (-1) _).mpr
          (adjMatrix_mulVec_subdividedStarNegOneVec hm k)⟩
    have hli : LinearIndependent ℝ (Submodule.subtype _ ∘ f) :=
      linearIndependent_subdividedStarNegOneVec hm
    simpa using
      (hli.of_comp ((uniformSubdividedStar m 2).eigenspace (-1)).subtype).fintype_card_le_finrank
  have hsum_le := sum_count_le_card S ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots
  have hcard_tot : ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.card = 2 * m + 1 := by
    have h := (uniformSubdividedStar m 2).card_spectrumMultiset
    rw [(uniformSubdividedStar m 2).spectrumMultiset_def] at h
    simpa [Fintype.card_option, Fintype.card_sigma, mul_comm, two_mul] using h
  have hn1 : r ∉ ({1, 0, -1, -r} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hn2 : (1 : ℝ) ∉ ({0, -1, -r} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hn3 : (0 : ℝ) ∉ ({-1, -r} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_⟩ <;> linarith
  have hn4 : (-1 : ℝ) ∉ ({-r} : Finset ℝ) := by simp only [Finset.mem_singleton]; linarith
  have hsum_S : ∑ θ ∈ S, ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count θ =
      ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count r +
      ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count 1 +
      ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count 0 +
      ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count (-1) +
      ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count (-r) := by
    dsimp only [S]
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
      Finset.sum_insert hn4, Finset.sum_singleton]; ring
  change ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count r = 1 ∧
    ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count (-r) = 1 ∧
    ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count 0 = 1 ∧
    ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count 1 = m - 1 ∧
    ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count (-1) = m - 1
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **Proposition 4, distinct eigenvalues**: For `2 ≤ m`, the distinct
eigenvalues of `uniformSubdividedStar m 2` are `√(m + 1), 1, 0, -1, -√(m + 1)`. -/
theorem roots_charpoly_subdividedStar {m : ℕ} (hm : 2 ≤ m) :
    (((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly).roots.toFinset =
      {Real.sqrt ((m : ℝ) + 1), 1, 0, -1, -Real.sqrt ((m : ℝ) + 1)} := by
  let r : ℝ := Real.sqrt ((m : ℝ) + 1)
  have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hr1 : 1 < r := by dsimp [r]; rw [Real.lt_sqrt (by norm_num)]; linarith
  let S : Finset ℝ := {r, 1, 0, -1, -r}
  obtain ⟨hcr, hcnr, hc0, hc1, hcn1⟩ := count_roots_charpoly_subdividedStar hm
  have hcard_tot : ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.card = 2 * m + 1 := by
    have h := (uniformSubdividedStar m 2).card_spectrumMultiset
    rw [(uniformSubdividedStar m 2).spectrumMultiset_def] at h
    simpa [Fintype.card_option, Fintype.card_sigma, mul_comm, two_mul] using h
  have hn1 : r ∉ ({1, 0, -1, -r} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hn2 : (1 : ℝ) ∉ ({0, -1, -r} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hn3 : (0 : ℝ) ∉ ({-1, -r} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_⟩ <;> linarith
  have hn4 : (-1 : ℝ) ∉ ({-r} : Finset ℝ) := by simp only [Finset.mem_singleton]; linarith
  have heq_card : ∑ θ ∈ S, ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count θ =
      ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.card := by
    dsimp only [S]
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
      Finset.sum_insert hn4, Finset.sum_singleton]
    dsimp [r] at *
    omega
  ext θ; rw [Multiset.mem_toFinset]; constructor
  · intro hθ; by_contra hnot
    have hle' :=
      sum_count_le_card (insert θ S) ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots
    rw [Finset.sum_insert hnot, heq_card] at hle'
    have hposθ : 1 ≤ ((uniformSubdividedStar m 2).adjMatrix ℝ).charpoly.roots.count θ :=
      Multiset.count_pos.mpr hθ
    omega
  · intro hθ; rw [← Multiset.count_pos]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl | rfl | rfl | rfl <;> dsimp [r] at * <;> omega

/-- **Corollary 2 (L534)**: For `2 ≤ m`, `uniformSubdividedStar m 2` is a periodic graph iff
`m + 1` is a square. -/
theorem isPeriodicGraph_subdividedStar_iff {m : ℕ} (hm : 2 ≤ m) :
    (uniformSubdividedStar m 2).IsPeriodicGraph ↔ IsSquare (m + 1) := by
  rw [(uniformSubdividedStar m 2).isPeriodicGraph_def]
  constructor
  · rintro ⟨τ, hτ⟩
    let v₀ : Option (Σ _ : Fin m, Fin 2) := some ⟨⟨0, by omega⟩, 0⟩
    have hrat := (hτ v₀).ratio_mem_range_ratCast
      (mem_eigenvalueSupport_of_eigenvector_apply_ne_zero (uniformSubdividedStar m 2)
        (adjMatrix_mulVec_subdividedStarPosSqrtVec m)
        (by simp only [v₀, subdividedStarPosSqrtVec, Fin.val_zero, ↓reduceIte, ne_eq]; positivity))
      (mem_eigenvalueSupport_of_eigenvector_apply_ne_zero (uniformSubdividedStar m 2)
        (adjMatrix_mulVec_subdividedStarNegSqrtVec m)
        (by simp only [v₀, subdividedStarNegSqrtVec, Fin.val_zero, ↓reduceIte, ne_eq,
          neg_eq_zero]; positivity))
      (mem_eigenvalueSupport_of_eigenvector_apply_ne_zero (uniformSubdividedStar m 2)
        (adjMatrix_mulVec_subdividedStarOneVec hm ⟨0, by omega⟩)
        (by simp [v₀, subdividedStarOneVec]))
      (mem_eigenvalueSupport_of_eigenvector_apply_ne_zero (uniformSubdividedStar m 2)
        (adjMatrix_mulVec_subdividedStarNegOneVec hm ⟨0, by omega⟩)
        (by simp [v₀, subdividedStarNegOneVec]))
      (by norm_num)
    have hsimp : (Real.sqrt ((m : ℝ) + 1) - -Real.sqrt ((m : ℝ) + 1)) / ((1 : ℝ) - -1) =
        Real.sqrt (((m + 1 : ℕ) : ℝ)) := by push_cast; ring
    by_contra hnsq
    exact (irrational_sqrt_natCast_iff.mpr hnsq) (hsimp ▸ hrat)
  · rintro ⟨s, hs⟩
    have hsqrt : Real.sqrt ((m : ℝ) + 1) = (s : ℝ) := by
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [← hcast, hs, Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg s)]
    refine ⟨2 * Real.pi, fun x ↦ ?_⟩
    rw [(uniformSubdividedStar m 2).isPeriodicAt_iff_norm_eq_one]; refine ⟨by positivity, ?_⟩
    rw [(uniformSubdividedStar m 2).quantumWalk_apply_eq_sum_eigenvalueSupport]
    have hterm : ∀ θ ∈ (uniformSubdividedStar m 2).eigenvalueSupport x,
        Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (θ : ℂ)) *
          ((uniformSubdividedStar m 2).spectralProj θ x x : ℂ) =
        ((uniformSubdividedStar m 2).spectralProj θ x x : ℂ) := by
      intro θ hθ
      have hmem := (uniformSubdividedStar m 2).eigenvalueSupport_subset_roots x hθ
      rw [roots_charpoly_subdividedStar hm, hsqrt] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hexp1 : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (θ : ℂ)) = 1 := by
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((s : ℝ) : ℂ) =
              (s : ℕ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_nat_mul_two_pi_mul_I]
        · rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ) = 2 * Real.pi * Complex.I by
              push_cast; ring, Complex.exp_two_pi_mul_I]
        · simp
        · rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) =
              (-1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_int_mul_two_pi_mul_I]
        · rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((-s : ℝ) : ℂ) =
              ((-(s : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp1, one_mul]
    rw [Finset.sum_congr rfl hterm]
    have hsum1 : ∑ θ ∈ (uniformSubdividedStar m 2).eigenvalueSupport x,
        ((uniformSubdividedStar m 2).spectralProj θ x x : ℂ) = 1 := by
      exact_mod_cast (uniformSubdividedStar m 2).sum_spectralProj_eigenvalueSupport_diag x
    rw [hsum1, norm_one]

/-- **Lemma 1**: For `1 ≤ m`, the eigenvalue support of the degree-`m` center
`none` in `uniformSubdividedStar m 2` is `{√(m + 1), 0, -√(m + 1)}`. -/
theorem eigenvalueSupport_subdividedStar_center {m : ℕ} (hm : 1 ≤ m) :
    (uniformSubdividedStar m 2).eigenvalueSupport none =
      {Real.sqrt ((m : ℝ) + 1), 0, -Real.sqrt ((m : ℝ) + 1)} := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  refine le_antisymm ?_ ?_
  · intro θ hθ
    set y := (uniformSubdividedStar m 2).spectralProj θ *ᵥ Pi.single none 1
    have hyu : y none ≠ 0 := by
      simpa [y, Matrix.mulVec_single_one] using
        ((uniformSubdividedStar m 2).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero
          none θ).mp hθ
    by_cases hθ0 : θ = 0
    · simp [hθ0]
    · obtain ⟨hu, hv, hw⟩ := (uniformSubdividedStar_two_adjMatrix_mulVec_eq_iff m θ y).mp
        (spectralProj_mulVec_single_eigenvector (uniformSubdividedStar m 2) θ none)
      have hrel : ∀ i : Fin m, (θ ^ 2 - 1) * y (some ⟨i, 0⟩) = θ * y none := fun i ↦ by
        have h1 := hv i; have h2 := hw i; linear_combination -θ * h1 - h2
      have hθsq1 : θ ^ 2 ≠ 1 := fun h1 ↦ by
        have h0 := hrel ⟨0, by omega⟩; rw [h1, sub_self, zero_mul] at h0
        exact mul_ne_zero hθ0 hyu h0.symm
      have hsum_rel : (θ ^ 2 - 1) * ∑ i : Fin m, y (some ⟨i, 0⟩) =
          (m : ℝ) * (θ * y none) := by rw [Finset.mul_sum]; simp_rw [hrel]; simp
      rw [hu] at hsum_rel
      have hsq : θ ^ 2 = (Real.sqrt ((m : ℝ) + 1)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have hfac : (θ ^ 2 - ((m : ℝ) + 1)) * (θ * y none) = 0 := by
          linear_combination hsum_rel
        have h0 := (mul_eq_zero.mp hfac).resolve_right (mul_ne_zero hθ0 hyu); linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> simp [h]
  · intro θ hθ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl | rfl
    · exact mem_eigenvalueSupport_of_eigenvector_apply_ne_zero (uniformSubdividedStar m 2)
        (adjMatrix_mulVec_subdividedStarPosSqrtVec m)
        (by simp only [subdividedStarPosSqrtVec, ne_eq]; positivity)
    · exact mem_eigenvalueSupport_of_eigenvector_apply_ne_zero (uniformSubdividedStar m 2)
        (adjMatrix_mulVec_subdividedStarZeroVec m) (by simp [subdividedStarZeroVec])
    · exact mem_eigenvalueSupport_of_eigenvector_apply_ne_zero (uniformSubdividedStar m 2)
        (adjMatrix_mulVec_subdividedStarNegSqrtVec m)
        (by simp only [subdividedStarNegSqrtVec, ne_eq]; positivity)

/-- **Corollary 3, first part (L547)**: For `1 ≤ m`, `uniformSubdividedStar m 2` is periodic at its
degree-`m` center `none` at time `2 * π / √(m + 1)`. -/
theorem isPeriodicAt_subdividedStar_center {m : ℕ} (hm : 1 ≤ m) :
    (uniformSubdividedStar m 2).IsPeriodicAt none
      (2 * Real.pi / Real.sqrt ((m : ℝ) + 1)) := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  rw [(uniformSubdividedStar m 2).isPeriodicAt_iff_norm_eq_one]; refine ⟨by positivity, ?_⟩
  rw [(uniformSubdividedStar m 2).quantumWalk_apply_eq_sum_eigenvalueSupport,
    eigenvalueSupport_subdividedStar_center hm]
  have hterm : ∀ θ ∈ ({Real.sqrt ((m : ℝ) + 1), 0, -Real.sqrt ((m : ℝ) + 1)} : Finset ℝ),
      Complex.exp (Complex.I * ((2 * Real.pi / Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) * (θ : ℂ)) *
        ((uniformSubdividedStar m 2).spectralProj θ none none : ℂ) =
      ((uniformSubdividedStar m 2).spectralProj θ none none : ℂ) := by
    intro θ hθ; simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
    have hs : (Real.sqrt ((m : ℝ) + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    have hexp1 :
        Complex.exp (Complex.I * ((2 * Real.pi / Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) * (θ : ℂ)) =
          1 := by
      rcases hθ with rfl | rfl | rfl
      · rw [show Complex.I * ((2 * Real.pi / Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) *
            (Real.sqrt ((m : ℝ) + 1) : ℂ) = 2 * Real.pi * Complex.I by push_cast; field_simp [hs],
          Complex.exp_two_pi_mul_I]
      · simp
      · rw [show Complex.I * ((2 * Real.pi / Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) *
            ((-Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) = (-1 : ℤ) * (2 * Real.pi * Complex.I) by
              push_cast; field_simp [hs],
          Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp1, one_mul]
  rw [Finset.sum_congr rfl hterm, ← eigenvalueSupport_subdividedStar_center hm]
  have hsum1 : ∑ θ ∈ (uniformSubdividedStar m 2).eigenvalueSupport none,
      ((uniformSubdividedStar m 2).spectralProj θ none none : ℂ) = 1 := by
    exact_mod_cast (uniformSubdividedStar m 2).sum_spectralProj_eigenvalueSupport_diag none
  rw [hsum1, norm_one]

/-- Degree of the center vertex `none` in `uniformSubdividedStar m 2`. -/
theorem degree_subdividedStar_center (m : ℕ) :
    (uniformSubdividedStar m 2).degree none = m := by
  have hnb : (uniformSubdividedStar m 2).neighborFinset none =
      Finset.univ.image (fun i : Fin m ↦ some ⟨i, 0⟩) := by
    ext x
    rcases x with _ | ⟨i, k⟩
    · simp
    · fin_cases k <;> simp [Fin.ext_iff]
  rw [← card_neighborFinset_eq_degree, hnb,
    Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h), Finset.card_fin]

/-- Degree of each center copy `(j, none)` in `blowUp n (uniformSubdividedStar m 2)`. -/
theorem degree_blowUp_subdividedStar_center (m n : ℕ) [NeZero n] (j : ZMod n) :
    (blowUp n (uniformSubdividedStar m 2)).degree (j, none) = n * m := by
  rw [degree_blowUp, degree_subdividedStar_center]

/-- Degree of each degree-`2` vertex `some ⟨i, 0⟩` in `uniformSubdividedStar m 2`. -/
theorem degree_subdividedStar_middle {m : ℕ} (i : Fin m) :
    (uniformSubdividedStar m 2).degree (some ⟨i, 0⟩) = 2 := by
  have hnb : (uniformSubdividedStar m 2).neighborFinset (some ⟨i, 0⟩) =
      {none, some ⟨i, 1⟩} := by
    ext x
    rcases x with _ | ⟨i', k'⟩
    · simp
    · fin_cases k'
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff, eq_comm]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair (by simp)]

/-- Degree of each middle copy `(j, some ⟨i, 0⟩)` in `blowUp 2 (uniformSubdividedStar m 2)`. -/
theorem degree_blowUp_two_subdividedStar_middle {m : ℕ} (j : ZMod 2) (i : Fin m) :
    (blowUp 2 (uniformSubdividedStar m 2)).degree (j, some ⟨i, 0⟩) = 4 := by
  rw [degree_blowUp, degree_subdividedStar_middle]

/-- In `blowUp 2 (uniformSubdividedStar m 2)`, the two copies `(0, some ⟨i, 0⟩)` and
`(1, some ⟨i, 0⟩)` of each degree-`2` vertex are twins. -/
theorem areTwins_blowUp_two_subdividedStar_middle (m : ℕ) (i : Fin m) :
    SimpleGraph.AreTwins (blowUp 2 (uniformSubdividedStar m 2))
      (0, some ⟨i, 0⟩) (1, some ⟨i, 0⟩) :=
  areTwins_blowUp_of_ne (n := 2) (uniformSubdividedStar m 2) (by decide) (some ⟨i, 0⟩)

/-- **Corollary 3, second part (L547)**: For `2 ≤ m` and `n ≥ 1` (`[NeZero n]`),
`blowUp n (uniformSubdividedStar m 2)` is periodic at `(j, none)` at time
`2 * π / (n * √(m + 1))`. -/
theorem isPeriodicAt_blowUp_subdividedStar_center {m n : ℕ} [NeZero n] (hm : 2 ≤ m)
    (j : ZMod n) :
    (blowUp n (uniformSubdividedStar m 2)).IsPeriodicAt (j, none)
      (2 * Real.pi / ((n : ℝ) * Real.sqrt ((m : ℝ) + 1))) := by
  by_cases hn : 2 ≤ n
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    rw [(blowUp n (uniformSubdividedStar m 2)).isPeriodicAt_iff_norm_eq_one]
    refine ⟨by positivity, ?_⟩
    rw [(blowUp n (uniformSubdividedStar m 2)).quantumWalk_apply_eq_sum_eigenvalueSupport,
      eigenvalueSupport_blowUp hn (uniformSubdividedStar m 2) j none,
      eigenvalueSupport_subdividedStar_center (by omega)]
    have hterm : ∀ μ ∈ insert (0 : ℝ)
        (({Real.sqrt ((m : ℝ) + 1), 0, -Real.sqrt ((m : ℝ) + 1)} : Finset ℝ).image
          fun θ ↦ (n : ℝ) * θ),
        Complex.exp
          (Complex.I * ((2 * Real.pi / ((n : ℝ) * Real.sqrt ((m : ℝ) + 1)) : ℝ) : ℂ) * (μ : ℂ)) *
          ((blowUp n (uniformSubdividedStar m 2)).spectralProj μ (j, none) (j, none) : ℂ) =
        ((blowUp n (uniformSubdividedStar m 2)).spectralProj μ (j, none) (j, none) : ℂ) := by
      intro μ hμ; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_singleton] at hμ
      have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs : (Real.sqrt ((m : ℝ) + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
      have hexp1 : Complex.exp
          (Complex.I * ((2 * Real.pi / ((n : ℝ) * Real.sqrt ((m : ℝ) + 1)) : ℝ) : ℂ) * (μ : ℂ)) =
          1 := by
        rcases hμ with rfl | ⟨θ, rfl | rfl | rfl, rfl⟩
        · simp
        · rw [show Complex.I * ((2 * Real.pi / ((n : ℝ) * Real.sqrt ((m : ℝ) + 1)) : ℝ) : ℂ) *
              (((n : ℝ) * Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) = 2 * Real.pi * Complex.I by
                push_cast; field_simp [hn_c, hs], Complex.exp_two_pi_mul_I]
        · simp
        · rw [show Complex.I * ((2 * Real.pi / ((n : ℝ) * Real.sqrt ((m : ℝ) + 1)) : ℝ) : ℂ) *
              (((n : ℝ) * (-Real.sqrt ((m : ℝ) + 1)) : ℝ) : ℂ) =
              (-1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hn_c, hs],
            Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp1, one_mul]
    rw [Finset.sum_congr rfl hterm, ← eigenvalueSupport_subdividedStar_center (by omega),
      ← eigenvalueSupport_blowUp hn (uniformSubdividedStar m 2) j none]
    have hsum1 : ∑ μ ∈ (blowUp n (uniformSubdividedStar m 2)).eigenvalueSupport (j, none),
        ((blowUp n (uniformSubdividedStar m 2)).spectralProj μ (j, none) (j, none) : ℂ) = 1 := by
      exact_mod_cast
        (blowUp n (uniformSubdividedStar m 2)).sum_spectralProj_eigenvalueSupport_diag (j, none)
    rw [hsum1, norm_one]
  · have hn1 : n = 1 := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    subst hn1
    have htau : 2 * Real.pi / (((1 : ℕ) : ℝ) * Real.sqrt ((m : ℝ) + 1)) =
        2 * Real.pi / Real.sqrt ((m : ℝ) + 1) := by simp
    rw [htau]
    let e : blowUp 1 (uniformSubdividedStar m 2) ≃g uniformSubdividedStar m 2 :=
      { toFun := fun p ↦ p.2
        invFun := fun v ↦ (0, v)
        left_inv := fun p ↦ Prod.ext (Subsingleton.elim 0 p.1) rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := blowUp_adj.symm }
    exact (e.isPeriodicAt_iff (j, none) (2 * Real.pi / Real.sqrt ((m : ℝ) + 1))).mp
      (isPeriodicAt_subdividedStar_center (Nat.le_of_succ_le hm))

private lemma eigenvalueSupport_subdividedStar_middle_subset {m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    (uniformSubdividedStar m 2).eigenvalueSupport (some ⟨i, 0⟩) ⊆
      {Real.sqrt ((m : ℝ) + 1), -Real.sqrt ((m : ℝ) + 1), 1, -1} := by
  by_cases hm2 : 2 ≤ m
  · intro θ hθ
    have hmem := (uniformSubdividedStar m 2).eigenvalueSupport_subset_roots (some ⟨i, 0⟩) hθ
    rw [roots_charpoly_subdividedStar hm2] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso
      refine not_mem_eigenvalueSupport_of_forall_eigenvector_eq_zero (uniformSubdividedStar m 2)
        (fun z hz ↦ ?_) hθ
      obtain ⟨_, _, hw⟩ := (uniformSubdividedStar_two_adjMatrix_mulVec_eq_iff m 0 z).mp hz
      simpa using hw i
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
  · have hm1 : m = 1 := by omega
    subst hm1; fin_cases i; intro θ hθ
    set y := (uniformSubdividedStar 1 2).spectralProj θ *ᵥ Pi.single (some ⟨0, 0⟩) 1
    have hy0 : y (some ⟨0, 0⟩) ≠ 0 := by
      simpa [y, Matrix.mulVec_single_one] using
        ((uniformSubdividedStar 1 2).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero
          (some ⟨0, 0⟩) θ).mp hθ
    obtain ⟨hu, hv, hw⟩ := (uniformSubdividedStar_two_adjMatrix_mulVec_eq_iff 1 θ y).mp
      (spectralProj_mulVec_single_eigenvector (uniformSubdividedStar 1 2) θ (some ⟨0, 0⟩))
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hu
    have hsq : θ ^ 2 = (Real.sqrt ((1 : ℕ) + 1 : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have h1 := hv 0; have h2 := hw 0
      have hfac : (θ ^ 2 - 2) * y (some ⟨0, 0⟩) = 0 := by linear_combination -θ * h1 - h2 - hu
      have h0 := (mul_eq_zero.mp hfac).resolve_right hy0; norm_num; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> simp [h]

/-- **Theorem 12, Case II**: If `m + 1 = s ^ 2` with `Odd s`, then
`blowUp 2 (uniformSubdividedStar m 2)` exhibits PST between `(0, some ⟨i, 0⟩)` and
`(1, some ⟨i, 0⟩)` at time `π / 2`. -/
theorem hasPerfectStateTransferAt_blowUp_two_subdividedStar_middle {m s : ℕ}
    (hs : Odd s) (hms : m + 1 = s ^ 2) (i : Fin m) :
    (blowUp 2 (uniformSubdividedStar m 2)).HasPerfectStateTransferAt
      (0, some ⟨i, 0⟩) (1, some ⟨i, 0⟩) (Real.pi / 2) := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  rw [(blowUp 2 (uniformSubdividedStar m 2)).hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨by intro h; exact zero_ne_one (congrArg Prod.fst h), by positivity, ?_⟩
  rw [quantumWalk_blowUp_apply_of_ne (by decide : 2 ≤ 2) (uniformSubdividedStar m 2)
    (Real.pi / 2) (by decide : (0 : ZMod 2) ≠ 1) (some ⟨i, 0⟩)]
  have hsqrt : Real.sqrt ((m : ℝ) + 1) = (s : ℝ) := by
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [← hcast, hms, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg s)]
  have hterm : ∀ θ ∈ (uniformSubdividedStar m 2).eigenvalueSupport (some ⟨i, 0⟩),
      (Complex.exp (Complex.I * 2 * (θ : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) - 1) *
        ((uniformSubdividedStar m 2).spectralProj θ (some ⟨i, 0⟩) (some ⟨i, 0⟩) : ℂ) =
      (-2 : ℂ) *
        ((uniformSubdividedStar m 2).spectralProj θ (some ⟨i, 0⟩) (some ⟨i, 0⟩) : ℂ) := by
    intro θ hθ
    have hsub := eigenvalueSupport_subdividedStar_middle_subset hm i hθ
    simp only [Finset.mem_insert, Finset.mem_singleton, hsqrt] at hsub
    obtain ⟨t, ht⟩ := hs
    have hexp : Complex.exp (Complex.I * 2 * (θ : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
      rcases hsub with rfl | rfl | rfl | rfl
      · rw [show Complex.I * 2 * ((s : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
            Complex.I * (((2 * (t : ℤ) + 1 : ℤ) : ℝ) * Real.pi : ℝ) by rw [ht]; push_cast; ring,
          exp_two_mul_pi_int_add_half]
      · rw [show Complex.I * 2 * ((-s : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
            Complex.I * (((2 * (-(t : ℤ) - 1) + 1 : ℤ) : ℝ) * Real.pi : ℝ) by
              rw [ht]; push_cast; ring, exp_two_mul_pi_int_add_half]
      · rw [show Complex.I * 2 * ((1 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
              push_cast; ring, Complex.exp_pi_mul_I]
      · rw [show Complex.I * 2 * ((-1 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
            Complex.I * (((2 * (-1 : ℤ) + 1 : ℤ) : ℝ) * Real.pi : ℝ) by push_cast; ring,
          exp_two_mul_pi_int_add_half]
    rw [hexp]
    ring
  have hsum_diag : ∑ θ ∈ (uniformSubdividedStar m 2).eigenvalueSupport (some ⟨i, 0⟩),
      ((uniformSubdividedStar m 2).spectralProj θ (some ⟨i, 0⟩) (some ⟨i, 0⟩) : ℂ) = 1 := by
    exact_mod_cast
      (uniformSubdividedStar m 2).sum_spectralProj_eigenvalueSupport_diag (some ⟨i, 0⟩)
  have htwo : ((2 : ℕ) : ℂ) = 2 := by norm_num
  rw [htwo, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_diag]
  norm_num

/-- **Theorem 12, middle-vertex characterization (L553)**: For `1 ≤ m` and `i : Fin m`, PGST
occurs between `(0, some ⟨i, 0⟩)` and `(1, some ⟨i, 0⟩)` in
`blowUp 2 (uniformSubdividedStar m 2)` iff `m + 1` is not an even square. -/
theorem hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_middle_iff {m : ℕ} (hm : 1 ≤ m)
    (i : Fin m) :
    (blowUp 2 (uniformSubdividedStar m 2)).HasPrettyGoodStateTransfer
      (0, some ⟨i, 0⟩) (1, some ⟨i, 0⟩) ↔
      ¬ ∃ s : ℕ, Even s ∧ m + 1 = s ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h0_not : (0 : ℝ) ∉ (uniformSubdividedStar m 2).eigenvalueSupport (some ⟨i, 0⟩) := by
    intro hmem
    have hsub := eigenvalueSupport_subdividedStar_middle_subset hm i hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
    have hpos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    rcases hsub with h | h | h | h <;> linarith
  constructor
  · rintro hpgst ⟨s, ⟨r, hr⟩, hs⟩
    have hr1 : 1 ≤ r := by nlinarith
    have hm2 : 2 ≤ m := by nlinarith
    have hsqrt : Real.sqrt ((m : ℝ) + 1) = ((2 * r : ℕ) : ℝ) := by
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [← hcast, hs, hr, show r + r = 2 * r by omega, Nat.cast_pow,
        Real.sqrt_sq (Nat.cast_nonneg _)]
    obtain ⟨τ, htend⟩ :=
      tendsto_exp_of_hasPrettyGoodStateTransfer_blowUp_two (uniformSubdividedStar m 2) h0_not hpgst
    have h1_mem : (1 : ℝ) ∈ (uniformSubdividedStar m 2).eigenvalueSupport (some ⟨i, 0⟩) := by
      by_cases hi0 : i.1 = 0
      · exact mem_eigenvalueSupport_of_eigenvector_apply_ne_zero (uniformSubdividedStar m 2)
          (adjMatrix_mulVec_subdividedStarOneVec hm2 ⟨0, by omega⟩)
          (by simp [subdividedStarOneVec, hi0])
      · exact mem_eigenvalueSupport_of_eigenvector_apply_ne_zero (uniformSubdividedStar m 2)
          (adjMatrix_mulVec_subdividedStarOneVec hm2 ⟨i.1 - 1, by omega⟩)
          (by simp [subdividedStarOneVec, hi0, Nat.sub_add_cancel (by omega : 1 ≤ i.1)])
    have hsr_mem :
        ((2 * r : ℕ) : ℝ) ∈ (uniformSubdividedStar m 2).eigenvalueSupport (some ⟨i, 0⟩) := by
      rw [← hsqrt]; exact mem_eigenvalueSupport_of_eigenvector_apply_ne_zero
        (uniformSubdividedStar m 2) (adjMatrix_mulVec_subdividedStarPosSqrtVec m)
        (by simp only [subdividedStarPosSqrtVec, Fin.val_zero, ↓reduceIte, ne_eq]; positivity)
    have hz1 := htend 1 h1_mem; have hzr := htend ((2 * r : ℕ) : ℝ) hsr_mem
    have hpow := hz1.pow (2 * r)
    have heq : (fun n ↦ Complex.exp (Complex.I * 2 * ((1 : ℝ) : ℂ) * (τ n : ℂ)) ^ (2 * r)) =
        (fun n ↦ Complex.exp (Complex.I * 2 * (((2 * r : ℕ) : ℝ) : ℂ) * (τ n : ℂ))) := by
      ext n; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hlim_eq : (-1 : ℂ) ^ (2 * r) = -1 := tendsto_nhds_unique (heq ▸ hpow) hzr
    rw [pow_mul, neg_one_sq, one_pow] at hlim_eq; norm_num at hlim_eq
  · intro hnot_even_sq
    by_cases hsq : IsSquare (m + 1)
    · obtain ⟨s, hs⟩ := hsq
      have hs_odd : Odd s := by
        rw [← Nat.not_even_iff_odd]; exact fun hev ↦ hnot_even_sq ⟨s, hev, by rw [hs, sq]⟩
      exact ((hasPerfectStateTransfer_def _ _ _).mpr
        ⟨_, hasPerfectStateTransferAt_blowUp_two_subdividedStar_middle
          hs_odd (by rw [hs, sq]) i⟩).hasPrettyGoodStateTransfer
    · have hirr : Irrational (Real.sqrt ((m : ℝ) + 1)) := by
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [← hcast]; exact irrational_sqrt_natCast_iff.mpr hsq
      have hli := linearIndependent_one_singleton hirr
      have happrox : ∀ k : ℕ, ∃ (q p : ℤ),
          |(q : ℝ) * Real.sqrt ((m : ℝ) + 1) - (p : ℝ) -
            (Real.sqrt ((m : ℝ) + 1) / 2 + 1 / 2)| <
            1 / (2 * Real.pi * ((k : ℝ) + 1)) := fun k ↦ by
        have hpos_eps : 0 < 1 / (2 * Real.pi * ((k : ℝ) + 1)) := by positivity
        obtain ⟨q, p, hqp⟩ := kronecker_approx_of_linearIndependent
          (fun _ : Unit ↦ Real.sqrt ((m : ℝ) + 1))
          (fun _ : Unit ↦ Real.sqrt ((m : ℝ) + 1) / 2 + 1 / 2) hli hpos_eps
        exact ⟨q, p (), hqp ()⟩
      choose q p hqp using happrox
      let τ : ℕ → ℝ := fun k ↦ ((2 * q k - 1 : ℤ) : ℝ) * (Real.pi / 2)
      have htend_sqrt := tendsto_exp_of_approx (θ := Real.sqrt ((m : ℝ) + 1)) (τ := τ) (p := p)
        (r := fun k ↦ (q k : ℝ) * Real.sqrt ((m : ℝ) + 1) - (p k : ℝ) -
          (Real.sqrt ((m : ℝ) + 1) / 2 + 1 / 2))
        (fun k ↦ by dsimp [τ]; push_cast; ring) hqp
      have htend_one : Filter.Tendsto
          (fun k ↦ Complex.exp (Complex.I * 2 * (1 : ℂ) * (τ k : ℂ)))
          Filter.atTop (𝓝 (-1)) := by
        refine tendsto_const_nhds.congr fun k ↦ ?_
        dsimp [τ]; symm
        have harg : Complex.I * 2 * (1 : ℂ) *
            ((((2 * q k - 1 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) =
            Complex.I * (((2 * (q k - 1) + 1 : ℤ) : ℝ) * Real.pi : ℝ) := by push_cast; ring
        rw [harg, exp_two_mul_pi_int_add_half]
      refine hasPrettyGoodStateTransfer_blowUp_two_of_tendsto (uniformSubdividedStar m 2)
        (some ⟨i, 0⟩) τ fun θ hθ ↦ ?_
      have hsub := eigenvalueSupport_subdividedStar_middle_subset hm i hθ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with rfl | rfl | rfl | rfl
      · exact htend_sqrt
      · exact tendsto_exp_neg_of_tendsto_exp htend_sqrt
      · exact htend_one
      · exact tendsto_exp_neg_of_tendsto_exp htend_one

/-- **Theorem 12 (no PGST at center, L553)**: In `blowUp 2 (uniformSubdividedStar m 2)`, no
center copy `(j, none)` exhibits PGST. -/
theorem not_hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_center (m : ℕ) (j : ZMod 2)
    (q : ZMod 2 × Option (Σ _ : Fin m, Fin 2)) :
    ¬ (blowUp 2 (uniformSubdividedStar m 2)).HasPrettyGoodStateTransfer (j, none) q := by
  refine not_hasPrettyGoodStateTransfer_blowUp_two_of_zero_mem (uniformSubdividedStar m 2) ?_ j q
  exact mem_eigenvalueSupport_of_eigenvector_apply_ne_zero (uniformSubdividedStar m 2)
    (adjMatrix_mulVec_subdividedStarZeroVec m) (by simp [subdividedStarZeroVec])

/-- **Theorem 12 (no PGST at leaves, L553)**: In `blowUp 2 (uniformSubdividedStar m 2)`, no
pendant copy `(j, some ⟨i, 1⟩)` exhibits PGST. -/
theorem not_hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_leaf {m : ℕ} (j : ZMod 2)
    (i : Fin m) (q : ZMod 2 × Option (Σ _ : Fin m, Fin 2)) :
    ¬ (blowUp 2 (uniformSubdividedStar m 2)).HasPrettyGoodStateTransfer (j, some ⟨i, 1⟩) q := by
  refine not_hasPrettyGoodStateTransfer_blowUp_two_of_zero_mem (uniformSubdividedStar m 2) ?_ j q
  exact mem_eigenvalueSupport_of_eigenvector_apply_ne_zero (uniformSubdividedStar m 2)
    (adjMatrix_mulVec_subdividedStarZeroVec m) (by simp [subdividedStarZeroVec])

/-- **Theorem 12, pair characterization (L553)**: For `1 ≤ m`,
`blowUp 2 (uniformSubdividedStar m 2)` exhibits PGST between `p` and `q` iff `m + 1` is not an
even square and `(p, q)` is a twin pair `((j, some ⟨i, 0⟩), (j + 1, some ⟨i, 0⟩))` arising from
a degree-`2` vertex of `uniformSubdividedStar m 2`. -/
theorem hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_pair_iff {m : ℕ} (hm : 1 ≤ m)
    (p q : ZMod 2 × Option (Σ _ : Fin m, Fin 2)) :
    (blowUp 2 (uniformSubdividedStar m 2)).HasPrettyGoodStateTransfer p q ↔
      (¬ ∃ s : ℕ, Even s ∧ m + 1 = s ^ 2) ∧
        ∃ (j : ZMod 2) (i : Fin m), p = (j, some ⟨i, 0⟩) ∧ q = (j + 1, some ⟨i, 0⟩) := by
  constructor
  · intro hpgst
    rcases p with ⟨j, u⟩
    have hq := hasPrettyGoodStateTransfer_blowUp_two_target_eq (uniformSubdividedStar m 2) hpgst
    dsimp only at hq
    rcases u with _ | ⟨i, k⟩
    · exact False.elim
        (not_hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_center m j q hpgst)
    · fin_cases k
      · have h01 : (blowUp 2 (uniformSubdividedStar m 2)).HasPrettyGoodStateTransfer
            (0, some ⟨i, 0⟩) (1, some ⟨i, 0⟩) := by
          rw [hq] at hpgst
          fin_cases j
          · exact hpgst
          · exact hpgst.symm
        exact ⟨(hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_middle_iff hm i).mp h01,
          j, i, rfl, hq⟩
      · exact False.elim
          (not_hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_leaf j i q hpgst)
  · rintro ⟨hnsq, j, i, rfl, rfl⟩
    have h01 := (hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_middle_iff hm i).mpr hnsq
    fin_cases j
    · exact h01
    · exact h01.symm

/-- **Theorem 12, twin and degree-`4` characterization (L553)**: Any pair `(p, q)` admitting PGST
in `blowUp 2 (uniformSubdividedStar m 2)` (`1 ≤ m`) consists of twin vertices of degree `4`
arising from a degree-`2` vertex of `uniformSubdividedStar m 2`. -/
theorem areTwins_and_degree_four_of_hasPrettyGoodStateTransfer_blowUp_two_subdividedStar {m : ℕ}
    (hm : 1 ≤ m) {p q : ZMod 2 × Option (Σ _ : Fin m, Fin 2)}
    (hpgst : (blowUp 2 (uniformSubdividedStar m 2)).HasPrettyGoodStateTransfer p q) :
    SimpleGraph.AreTwins (blowUp 2 (uniformSubdividedStar m 2)) p q ∧
    (blowUp 2 (uniformSubdividedStar m 2)).degree p = 4 ∧
    (blowUp 2 (uniformSubdividedStar m 2)).degree q = 4 ∧
    ∃ (j : ZMod 2) (i : Fin m), p = (j, some ⟨i, 0⟩) ∧ q = (j + 1, some ⟨i, 0⟩) := by
  obtain ⟨_, j, i, rfl, rfl⟩ :=
    (hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_pair_iff hm p q).mp hpgst
  refine ⟨areTwins_blowUp_of_ne (n := 2) (uniformSubdividedStar m 2) ?_ (some ⟨i, 0⟩),
    degree_blowUp_two_subdividedStar_middle j i,
    degree_blowUp_two_subdividedStar_middle (j + 1) i, j, i, rfl, rfl⟩
  intro h
  fin_cases j <;> cases h

/-- **Theorem 12 (`m = 2` boundary counterexample)**: For `m = 2`, the centers `(0, none)` and
`(1, none)` in `blowUp 2 (uniformSubdividedStar 2 2)` are twins of degree `4`, yet they do not
exhibit PGST. -/
theorem not_hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_two_center :
    (blowUp 2 (uniformSubdividedStar 2 2)).degree (0, none) = 4 ∧
    (blowUp 2 (uniformSubdividedStar 2 2)).degree (1, none) = 4 ∧
    SimpleGraph.AreTwins (blowUp 2 (uniformSubdividedStar 2 2)) (0, none) (1, none) ∧
    ¬ (blowUp 2 (uniformSubdividedStar 2 2)).HasPrettyGoodStateTransfer (0, none) (1, none) :=
  ⟨degree_blowUp_subdividedStar_center 2 2 0,
   degree_blowUp_subdividedStar_center 2 2 1,
   areTwins_blowUp_of_ne (n := 2) (uniformSubdividedStar 2 2) (by decide) none,
   not_hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_center 2 0 (1, none)⟩

/-- **Theorem 12, existence characterization (L553)**: For `1 ≤ m`,
`blowUp 2 (uniformSubdividedStar m 2)` admits PGST iff `m + 1` is not an even square. -/
theorem hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_iff {m : ℕ} (hm : 1 ≤ m) :
    (∃ p q, (blowUp 2 (uniformSubdividedStar m 2)).HasPrettyGoodStateTransfer p q) ↔
      ¬ ∃ s : ℕ, Even s ∧ m + 1 = s ^ 2 := by
  let i₀ : Fin m := ⟨0, by omega⟩
  constructor
  · rintro ⟨p, q, hpgst⟩
    exact ((hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_pair_iff hm p q).mp hpgst).1
  · intro h
    exact ⟨(0, some ⟨i₀, 0⟩), (1, some ⟨i₀, 0⟩),
      (hasPrettyGoodStateTransfer_blowUp_two_subdividedStar_middle_iff hm i₀).mpr h⟩

end SubdividedStar

end Papers.arxiv_2308_13887
