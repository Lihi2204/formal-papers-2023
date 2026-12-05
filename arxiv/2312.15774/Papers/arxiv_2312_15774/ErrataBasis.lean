module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2312_15774.CavityDeriv
public import Papers.arxiv_2312_15774.FixedPoint
public import Papers.arxiv_2312_15774.Rewrite

import Mathlib.Tactic

/-!
# Source Discrepancies: Basis, Overlap Concentration, and Signed Derivative

This module records formal counterexamples on canonical Ghatak-Sherrington spin-glass carriers
under the standing high-temperature hypotheses (`1 ≤ S`, `1 ≤ N`, `0 < β` or `0 ≤ β < betaTilde S`,
`0 ≤ h`, `D : ℝ`) for mathematical discrepancies in `arXiv:2312.15774v1`.
All proofs use only standard Lean axioms.

## Main declarations

- **Overlap concentration exponent**: `counterexample_prop_ac21_S_sq`.
- **Target overlap diagonal/off-diagonal convention**: `literalTargetOverlap`,
  `counterexample_def_q_swapped`.
- **Site-wise vs scalar quenched spin moments**: `literalBasisS1`,
  `counterexample_def_basis_scalar_site`.
- **Zero-field orthogonality on correlated basis pairs**:
  `counterexample_lem_independence_converse`.
- **Signed cavity-derivative parity and remainder sign**: `literalSetSign`,
  `literalDerivativeTwoRHS`, `counterexample_derivative_two_set_sign`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v1`):
  - `\label{prop:ac21}` (line 170), `\label{def:q}` (lines 187–190), `\label{thm:main}` (line 221),
    `\label{def:basis}` (lines 313–318), `\label{lem:independence}` (lines 330–334),
    `\label{derivative-2}` (lines 580–585).
-/

public section

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_15774

open scoped Spin

/-! ### 0. Zero-Field Replica-Flip Symmetries, `Spin 1` Summation, and Parameter Continuity -/

private def flipReplica {N S n : ℕ} (r₀ : Fin n) (σ : Fin n → Config N S) :
    Fin n → Config N S :=
  fun r ↦ if r = r₀ then Config.flip (σ r) else σ r

private lemma flipReplica_flipReplica {N S n : ℕ} (r₀ : Fin n) (σ : Fin n → Config N S) :
    flipReplica r₀ (flipReplica r₀ σ) = σ := by
  ext r i
  by_cases hr : r = r₀ <;> simp [flipReplica, hr]

private def flipReplicaEquiv {N S n : ℕ} (r₀ : Fin n) : Equiv.Perm (Fin n → Config N S) where
  toFun := flipReplica r₀
  invFun := flipReplica r₀
  left_inv := flipReplica_flipReplica r₀
  right_inv := flipReplica_flipReplica r₀

private lemma quenchedExpect_flipReplica_zero {N S n : ℕ} (β D : ℝ) (g : Disorder N)
    (r₀ : Fin n) (f : (Fin n → Config N S) → ℝ) :
    quenchedExpect β D 0 g (fun σ ↦ f (flipReplica r₀ σ)) = quenchedExpect β D 0 g f := by
  rw [quenchedExpect_def, quenchedExpect_def]
  congr 1
  conv_rhs =>
    rw [← Equiv.sum_comp (flipReplicaEquiv r₀)
      (fun σ : Fin n → Config N S ↦ f σ * ∏ k : Fin n, gibbsWeight β D 0 g (σ k))]
  refine Finset.sum_congr rfl fun σ hm ↦ ?_
  have hprod : (∏ k : Fin n, gibbsWeight β D 0 g (flipReplicaEquiv r₀ σ k)) =
      ∏ k : Fin n, gibbsWeight β D 0 g (σ k) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    change gibbsWeight β D 0 g (flipReplica r₀ σ k) = gibbsWeight β D 0 g (σ k)
    by_cases hkr : k = r₀
    · simp [flipReplica, hkr, gibbsWeight_flip_zero]
    · simp [flipReplica, hkr]
  exact congrArg (f (flipReplica r₀ σ) * ·) hprod.symm

private lemma quenchedExpect_eq_zero_of_odd_flipReplica {N S n : ℕ} (β D : ℝ) (g : Disorder N)
    (r₀ : Fin n) {f : (Fin n → Config N S) → ℝ}
    (hodd : ∀ σ, f (flipReplica r₀ σ) = -f σ) :
    quenchedExpect β D 0 g f = 0 := by
  have h1 := quenchedExpect_flipReplica_zero β D g r₀ f
  simp_rw [hodd] at h1
  rw [quenchedExpect_neg] at h1
  linarith

private lemma quenchedSiteMean_zero_field {N S : ℕ} (β D : ℝ) (g : Disorder N) (i : Fin N) :
    quenchedSiteMean (S := S) β D 0 g i = 0 := by
  rw [quenchedSiteMean_def]
  refine quenchedExpect_eq_zero_of_odd_flipReplica β D g 0 fun σ ↦ ?_
  simp [flipReplica]

private lemma nu_overlap_eq_zero_of_ne {N S n : ℕ} (β D : ℝ) {k l : Fin n} (hkl : k ≠ l) :
    nu (N := N) (S := S) (n := n) β D 0 (overlap k l) = 0 := by
  rw [nu_def]
  have hkl' : ¬(l = k) := fun h ↦ hkl h.symm
  have hq : ∀ g : Disorder N,
      quenchedExpect (N := N) (S := S) (n := n) β D 0 g (overlap k l) = 0 := fun g ↦
    quenchedExpect_eq_zero_of_odd_flipReplica β D g k fun σ ↦ by
      simp only [overlap_def, flipReplica, ↓reduceIte, hkl', Config.flip_apply,
        Spin.toReal_neg, neg_mul, Finset.sum_neg_distrib, neg_div]
  simp_rw [hq, integral_zero]

private lemma continuous_nu_beta {N S n : ℕ} (D h : ℝ) (f : (Fin n → Config N S) → ℝ) :
    Continuous (fun β : ℝ ↦ nu β D h f) := by
  have hham : ∀ (g : Disorder N) (τ : Config N S),
      Continuous (fun β : ℝ ↦ hamiltonian β D h g τ) := fun g τ ↦ by
    simp_rw [hamiltonian_def]; fun_prop
  have hgibbs : ∀ (g : Disorder N) (τ : Config N S),
      Continuous (fun β : ℝ ↦ gibbsWeight β D h g τ) := fun g τ ↦ by
    simp_rw [gibbsWeight_def]; exact Real.continuous_exp.comp (hham g τ)
  have hpart : ∀ g : Disorder N,
      Continuous (fun β : ℝ ↦ partitionFun (S := S) β D h g) := fun g ↦ by
    simp_rw [partitionFun_def]
    exact continuous_finsetSum Finset.univ fun τ _ ↦ hgibbs g τ
  have hqe : ∀ g : Disorder N, Continuous (fun β : ℝ ↦ quenchedExpect β D h g f) := fun g ↦ by
    simp_rw [quenchedExpect_def]
    refine Continuous.div ?_ ((hpart g).pow n)
      (fun β ↦ pow_ne_zero n (partitionFun_ne_zero (S := S) β D h g))
    exact continuous_finsetSum Finset.univ fun σ _ ↦
      continuous_const.mul (continuous_finsetProd Finset.univ fun k _ ↦ hgibbs g (σ k))
  simp_rw [nu_def]
  exact MeasureTheory.continuous_of_dominated
    (fun β ↦ (continuous_quenchedExpect β D h f).aestronglyMeasurable)
    (fun β ↦ Filter.Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs]; exact abs_quenchedExpect_le_sum β D h g f)
    (integrable_const (∑ σ : Fin n → Config N S, |f σ|))
    (Filter.Eventually.of_forall hqe)

private lemma spin_toReal_injective {S : ℕ} : Function.Injective (Spin.toReal (S := S)) := by
  intro a b hab
  have ha : Spin.toReal a = (a.1 : ℝ) := Spin.toReal_mk a.1 a.2
  have hb : Spin.toReal b = (b.1 : ℝ) := Spin.toReal_mk b.1 b.2
  apply Subtype.ext
  exact_mod_cast ha.symm.trans (hab.trans hb)

private def spinOneEquivFin3 : Fin 3 ≃ Spin 1 where
  toFun i := match i with
    | 0 => Spin.bot 1
    | 1 => Spin.zero 1
    | 2 => Spin.top 1
  invFun s := if s.1 = -1 then 0 else if s.1 = 0 then 1 else 2
  left_inv i := by
    have hb : (Spin.bot 1).1 = -1 := by
      have h : ((Spin.bot 1).1 : ℝ) = -1 := by
        rw [← Spin.toReal_mk (Spin.bot 1).1 (Spin.bot 1).2, Spin.toReal_bot]; norm_num
      exact_mod_cast h
    have hz : (Spin.zero 1).1 = 0 := by
      have h : ((Spin.zero 1).1 : ℝ) = 0 := by
        rw [← Spin.toReal_mk (Spin.zero 1).1 (Spin.zero 1).2, Spin.toReal_zero]
      exact_mod_cast h
    have ht : (Spin.top 1).1 = 1 := by
      have h : ((Spin.top 1).1 : ℝ) = 1 := by
        rw [← Spin.toReal_mk (Spin.top 1).1 (Spin.top 1).2, Spin.toReal_top]; norm_num
      exact_mod_cast h
    fin_cases i <;> simp [hb, hz, ht]
  right_inv s := by
    have h1 := s.2.1
    have h2 := s.2.2
    have hs_real : Spin.toReal s = (s.1 : ℝ) := Spin.toReal_mk s.1 s.2
    rcases (by omega : s.1 = -1 ∨ s.1 = 0 ∨ s.1 = 1) with hs | hs | hs
    · simp only [hs, ↓reduceIte]
      exact spin_toReal_injective (by simp [hs_real, hs])
    · have hne : (-1 : ℤ) ≠ 0 := by decide
      simp only [hs, hne.symm, ↓reduceIte]
      exact spin_toReal_injective (by simp [hs_real, hs])
    · have hne1 : (1 : ℤ) ≠ -1 := by decide
      have hne0 : (1 : ℤ) ≠ 0 := by decide
      simp only [hs, hne1, hne0, ↓reduceIte]
      exact spin_toReal_injective (by simp [hs_real, hs])

private lemma sum_spin_one {α : Type*} [AddCommMonoid α] (f : Spin 1 → α) :
    (∑ s : Spin 1, f s) = f (Spin.bot 1) + f (Spin.zero 1) + f (Spin.top 1) := by
  rw [← Equiv.sum_comp spinOneEquivFin3 f, Fin.sum_univ_three]
  rfl

private lemma exp_add_exp_neg_ge_two (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
  have hpos : 0 < Real.exp (-x) := Real.exp_pos _
  have hexp : Real.exp (-x) * (Real.exp x - 1) ^ 2 = Real.exp x + Real.exp (-x) - 2 := by
    calc
      Real.exp (-x) * (Real.exp x - 1) ^ 2
        = (Real.exp x * Real.exp (-x)) * Real.exp x - 2 * (Real.exp x * Real.exp (-x)) +
            Real.exp (-x) := by ring
      _ = Real.exp x + Real.exp (-x) - 2 := by rw [hprod]; ring
  linarith [mul_nonneg hpos.le hsq]

private lemma exp_add_exp_neg_gt_two {x : ℝ} (hx : x ≠ 0) :
    2 < Real.exp x + Real.exp (-x) := by
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hne : Real.exp x - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h1 ↦ hx (Real.exp_injective (h1.trans Real.exp_zero.symm))
  have hsq : 0 < (Real.exp x - 1) ^ 2 := sq_pos_of_ne_zero hne
  have hpos : 0 < Real.exp (-x) := Real.exp_pos _
  have hexp : Real.exp (-x) * (Real.exp x - 1) ^ 2 = Real.exp x + Real.exp (-x) - 2 := by
    calc
      Real.exp (-x) * (Real.exp x - 1) ^ 2
        = (Real.exp x * Real.exp (-x)) * Real.exp x - 2 * (Real.exp x * Real.exp (-x)) +
            Real.exp (-x) := by ring
      _ = Real.exp x + Real.exp (-x) - 2 := by rw [hprod]; ring
  linarith [mul_pos hpos hsq]

/-! ### 1. Proposition 1.1 (`\label{prop:ac21}`): `16 S^2 / N` vs `16 S^4 / N` -/

private lemma spin_five_sq_mean_gt_twenty_four :
    24 < (∑ s : Spin 5, (Spin.toReal s) ^ 2 * Real.exp (10 * (Spin.toReal s) ^ 2)) /
      (∑ s : Spin 5, Real.exp (10 * (Spin.toReal s) ^ 2)) := by
  have hden : 0 < ∑ s : Spin 5, Real.exp (10 * (Spin.toReal s) ^ 2) :=
    Finset.sum_pos (fun s _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [lt_div_iff₀ hden]
  suffices hdiff : 0 < ∑ s : Spin 5,
      ((Spin.toReal s) ^ 2 - 24) * Real.exp (10 * (Spin.toReal s) ^ 2) by
    have heq : (∑ s : Spin 5,
          ((Spin.toReal s) ^ 2 - 24) * Real.exp (10 * (Spin.toReal s) ^ 2)) =
        (∑ s : Spin 5, (Spin.toReal s) ^ 2 * Real.exp (10 * (Spin.toReal s) ^ 2)) -
          24 * (∑ s : Spin 5, Real.exp (10 * (Spin.toReal s) ^ 2)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    linarith
  let ends : Finset (Spin 5) := {Spin.top 5, Spin.bot 5}
  have hne_tb : Spin.top 5 ≠ Spin.bot 5 := by
    intro h
    have hv := congrArg Spin.toReal h
    simp at hv; norm_num at hv
  have hsplit := (Finset.sum_sdiff (s₁ := ends) (s₂ := Finset.univ)
    (Finset.subset_univ ends)
    (f := fun s : Spin 5 ↦ ((Spin.toReal s) ^ 2 - 24) * Real.exp (10 * (Spin.toReal s) ^ 2))).symm
  rw [hsplit]
  have hends : (∑ s ∈ ends,
      ((Spin.toReal s) ^ 2 - 24) * Real.exp (10 * (Spin.toReal s) ^ 2)) =
      2 * Real.exp 250 := by
    rw [Finset.sum_pair hne_tb]
    simp only [Spin.toReal_top, Spin.toReal_bot]
    norm_num
    ring
  have hrest_term : ∀ s ∈ Finset.univ \ ends,
      -24 * Real.exp 160 ≤
        ((Spin.toReal s) ^ 2 - 24) * Real.exp (10 * (Spin.toReal s) ^ 2) := by
    intro s hs
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, ends, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hs
    have h1 := s.2.1
    have h2 := s.2.2
    have hs_real : Spin.toReal s = (s.1 : ℝ) := Spin.toReal_mk s.1 s.2
    have hne_top : s.1 ≠ 5 := fun h5 ↦
      hs.1 (spin_toReal_injective (by simp [hs_real, h5]))
    have hne_bot : s.1 ≠ -5 := fun hm5 ↦
      hs.2 (spin_toReal_injective (by simp [hs_real, hm5]))
    have habs : |s.1| ≤ 4 := abs_le.mpr ⟨by omega, by omega⟩
    have hsq_le : (Spin.toReal s) ^ 2 ≤ 16 := by
      rw [hs_real, ← sq_abs]
      have hr : |(s.1 : ℝ)| ≤ 4 := by exact_mod_cast habs
      exact (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans_eq (by norm_num)
    have hexp_le : Real.exp (10 * (Spin.toReal s) ^ 2) ≤ Real.exp 160 :=
      Real.exp_le_exp.mpr (by linarith)
    have hsub_ge : (-24 : ℝ) ≤ (Spin.toReal s) ^ 2 - 24 := by linarith [sq_nonneg (Spin.toReal s)]
    calc
      -24 * Real.exp 160 ≤ -24 * Real.exp (10 * (Spin.toReal s) ^ 2) := by
        linarith
      _ ≤ ((Spin.toReal s) ^ 2 - 24) * Real.exp (10 * (Spin.toReal s) ^ 2) :=
        mul_le_mul_of_nonneg_right hsub_ge (Real.exp_pos _).le
  have hcard_ends : ends.card = 2 := Finset.card_pair hne_tb
  have hcard_rest : (Finset.univ \ ends).card = 9 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ ends), Finset.card_univ, Spin.card 5,
      hcard_ends]
  have hrest : -216 * Real.exp 160 ≤
      ∑ s ∈ Finset.univ \ ends,
        ((Spin.toReal s) ^ 2 - 24) * Real.exp (10 * (Spin.toReal s) ^ 2) := by
    calc
      -216 * Real.exp 160 = ((9 : ℕ) : ℝ) * (-24 * Real.exp 160) := by push_cast; ring
      _ = ∑ _s ∈ Finset.univ \ ends, (-24 * Real.exp 160) := by
          rw [Finset.sum_const, hcard_rest, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Finset.univ \ ends,
            ((Spin.toReal s) ^ 2 - 24) * Real.exp (10 * (Spin.toReal s) ^ 2) :=
          Finset.sum_le_sum hrest_term
  have hexp90 : (108 : ℝ) < Real.exp 90 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ 90 ≤ Real.exp 90 := by
      have heq : (Real.exp 1) ^ 90 = Real.exp 90 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [← heq]
      exact pow_le_pow_left₀ (by positivity) h2e 90
    exact lt_of_lt_of_le (by norm_num : (108 : ℝ) < 2 ^ 90) hpow
  have hexp250 : Real.exp 250 = Real.exp 90 * Real.exp 160 := by
    rw [← Real.exp_add]; norm_num
  have h160 : 0 < Real.exp 160 := Real.exp_pos 160
  rw [hends, hexp250]
  nlinarith

private lemma nu_zero_overlap_sq_gt_two_hundred :
    200 < nu (N := 2) (S := 5) (n := 2) 0 10 0 (fun σ ↦ (overlap 0 1 σ) ^ 2) := by
  have hg_indep : ∀ (g : Disorder 2) (f : (Fin 2 → Config 2 5) → ℝ),
      quenchedExpect 0 10 0 g f = quenchedExpect 0 10 0 0 f := by
    intro g f
    have hw : ∀ τ : Config 2 5, gibbsWeight 0 10 0 g τ = gibbsWeight 0 10 0 0 τ := fun τ ↦ by
      simp [gibbsWeight_def, hamiltonian_def]
    simp only [quenchedExpect_def, partitionFun_def, hw]
  have hnu_eq : nu (N := 2) (S := 5) (n := 2) 0 10 0 (fun σ ↦ (overlap 0 1 σ) ^ 2) =
      quenchedExpect (N := 2) (S := 5) (n := 2) 0 10 0 0 (fun σ ↦ (overlap 0 1 σ) ^ 2) := by
    rw [nu_def]
    simp_rw [hg_indep _ (fun σ ↦ (overlap 0 1 σ) ^ 2), integral_const, probReal_univ, one_smul]
  rw [hnu_eq]
  have hexp_ov : (fun σ : Fin 2 → Config 2 5 ↦ (overlap 0 1 σ) ^ 2) =
      fun σ ↦
        ((Spin.toReal (σ 0 0)) ^ 2 * (Spin.toReal (σ 1 0)) ^ 2 +
          (Spin.toReal (σ 0 1)) ^ 2 * (Spin.toReal (σ 1 1)) ^ 2 +
          2 * ((Spin.toReal (σ 0 0) * Spin.toReal (σ 0 1)) *
            (Spin.toReal (σ 1 0) * Spin.toReal (σ 1 1)))) / 4 := by
    ext σ
    rw [overlap_def, Fin.sum_univ_two]
    ring
  let e₀ : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let e₁ : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have he0 : e₀ 0 = 0 := rfl
  have he1 : e₁ 0 = 1 := rfl
  have hdisj : ∀ i j : Fin 1, e₀ i ≠ e₁ j := fun _ _ h0 ↦ by
    have : (0 : Fin 2) = 1 := h0; simp at this
  have h00 : quenchedExpect (N := 2) (S := 5) (n := 2) 0 10 0 0
      (fun σ ↦ (Spin.toReal (σ 0 0)) ^ 2 * (Spin.toReal (σ 1 0)) ^ 2) =
      (quenchedSiteSqMean (N := 2) (S := 5) 0 10 0 0 0) ^ 2 := by
    have hs := quenchedExpect_mul_of_disjoint (N := 2) (S := 5) 0 10 0 0 e₀ e₁ hdisj
      (fun τ : Fin 1 → Config 2 5 ↦ (Spin.toReal (τ 0 0)) ^ 2)
      (fun τ : Fin 1 → Config 2 5 ↦ (Spin.toReal (τ 0 0)) ^ 2)
    simpa only [Function.comp_apply, he0, he1, quenchedSiteSqMean_def, sq] using hs
  have h11 : quenchedExpect (N := 2) (S := 5) (n := 2) 0 10 0 0
      (fun σ ↦ (Spin.toReal (σ 0 1)) ^ 2 * (Spin.toReal (σ 1 1)) ^ 2) =
      (quenchedSiteSqMean (N := 2) (S := 5) 0 10 0 0 1) ^ 2 := by
    have hs := quenchedExpect_mul_of_disjoint (N := 2) (S := 5) 0 10 0 0 e₀ e₁ hdisj
      (fun τ : Fin 1 → Config 2 5 ↦ (Spin.toReal (τ 0 1)) ^ 2)
      (fun τ : Fin 1 → Config 2 5 ↦ (Spin.toReal (τ 0 1)) ^ 2)
    simpa only [Function.comp_apply, he0, he1, quenchedSiteSqMean_def, sq] using hs
  have hcross : 0 ≤ quenchedExpect (N := 2) (S := 5) (n := 2) 0 10 0 0
      (fun σ ↦ (Spin.toReal (σ 0 0) * Spin.toReal (σ 0 1)) *
        (Spin.toReal (σ 1 0) * Spin.toReal (σ 1 1))) := by
    have hs := quenchedExpect_mul_of_disjoint (N := 2) (S := 5) 0 10 0 0 e₀ e₁ hdisj
      (fun τ : Fin 1 → Config 2 5 ↦ Spin.toReal (τ 0 0) * Spin.toReal (τ 0 1))
      (fun τ : Fin 1 → Config 2 5 ↦ Spin.toReal (τ 0 0) * Spin.toReal (τ 0 1))
    have hsq : quenchedExpect (N := 2) (S := 5) (n := 2) 0 10 0 0
        (fun σ ↦ (Spin.toReal (σ 0 0) * Spin.toReal (σ 0 1)) *
          (Spin.toReal (σ 1 0) * Spin.toReal (σ 1 1))) =
        (quenchedExpect (N := 2) (S := 5) (n := 1) 0 10 0 0
          (fun τ ↦ Spin.toReal (τ 0 0) * Spin.toReal (τ 0 1))) ^ 2 := by
      simpa only [Function.comp_apply, he0, he1, sq] using hs
    rw [hsq]
    exact sq_nonneg _
  have hsite_symm : quenchedSiteSqMean (N := 2) (S := 5) 0 10 0 0 1 =
      quenchedSiteSqMean (N := 2) (S := 5) 0 10 0 0 0 := by
    rw [quenchedSiteSqMean_def, quenchedSiteSqMean_def]
    let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hg0 : Disorder.sitePerm π (0 : Disorder 2) = 0 := by ext b; simp
    have hp := quenchedExpect_disorderSitePerm (N := 2) (S := 5) (n := 1) 0 10 0 π 0
      (fun τ ↦ (Spin.toReal (τ 0 0)) ^ 2)
    rw [hg0] at hp
    simpa [Config.sitePerm_apply, π] using hp.symm
  have hqe_ge : (quenchedSiteSqMean (N := 2) (S := 5) 0 10 0 0 0) ^ 2 / 2 ≤
      quenchedExpect (N := 2) (S := 5) (n := 2) 0 10 0 0 (fun σ ↦ (overlap 0 1 σ) ^ 2) := by
    rw [hexp_ov, quenchedExpect_div_const, quenchedExpect_add, quenchedExpect_add,
      quenchedExpect_const_mul, h00, h11, hsite_symm]
    linarith
  have hsite_val : quenchedSiteSqMean (N := 2) (S := 5) 0 10 0 0 0 =
      (∑ s : Spin 5, (Spin.toReal s) ^ 2 * Real.exp (10 * (Spin.toReal s) ^ 2)) /
        (∑ s : Spin 5, Real.exp (10 * (Spin.toReal s) ^ 2)) := by
    rw [quenchedSiteSqMean_def, quenchedExpect_def, pow_one]
    let E1 : (Fin 1 → Config 2 5) ≃ Spin 5 × Spin 5 :=
      (Equiv.funUnique (Fin 1) (Config 2 5)).trans (finTwoArrowEquiv (Spin 5))
    have hw_prod : ∀ τ : Config 2 5, gibbsWeight 0 10 0 0 τ =
        Real.exp (10 * (Spin.toReal (τ 0)) ^ 2) * Real.exp (10 * (Spin.toReal (τ 1)) ^ 2) := by
      intro τ
      rw [gibbsWeight_def, hamiltonian_def, Fin.sum_univ_two, zero_div, zero_mul, zero_add,
        zero_mul, add_zero, mul_add, Real.exp_add]
    have hnum : (∑ σ : Fin 1 → Config 2 5,
          (Spin.toReal (σ 0 0)) ^ 2 * ∏ k : Fin 1, gibbsWeight 0 10 0 0 (σ k)) =
        (∑ s : Spin 5, (Spin.toReal s) ^ 2 * Real.exp (10 * (Spin.toReal s) ^ 2)) *
          (∑ s : Spin 5, Real.exp (10 * (Spin.toReal s) ^ 2)) := by
      rw [← Equiv.sum_comp E1.symm, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Fin.prod_univ_one, hw_prod]
      have h0 : E1.symm (s₀, s₁) 0 0 = s₀ := rfl
      have h1 : E1.symm (s₀, s₁) 0 1 = s₁ := rfl
      rw [h0, h1, mul_assoc]
    have hden : partitionFun (N := 2) (S := 5) 0 10 0 0 =
        (∑ s : Spin 5, Real.exp (10 * (Spin.toReal s) ^ 2)) *
          (∑ s : Spin 5, Real.exp (10 * (Spin.toReal s) ^ 2)) := by
      rw [partitionFun_def, ← Equiv.sum_comp (finTwoArrowEquiv (Spin 5)).symm,
        Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [hw_prod]
      rfl
    have hZ1_ne : (∑ s : Spin 5, Real.exp (10 * (Spin.toReal s) ^ 2)) ≠ 0 :=
      (Finset.sum_pos (fun s _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
    rw [hnum, hden, mul_div_mul_right _ _ hZ1_ne]
  have hgt24 : 24 < quenchedSiteSqMean (N := 2) (S := 5) 0 10 0 0 0 := by
    rw [hsite_val]; exact spin_five_sq_mean_gt_twenty_four
  nlinarith

/-- Counterexample for the `16 S^2 / N` exponent in Proposition 1.1 (`\label{prop:ac21}`,
`main.tex:170`): at `S = 5`, `N = 2`, `D = 10`, and `h = 0`, every neighborhood `(0, β_tilde)` of
`0` contains an inverse temperature `β > 0` such that `ν((R_{0, 1} - q)^2) > 16 · 5^2 / 2` for
every `q ∈ ℝ` (matching the `16 S^4 / N` scaling of `\cite[Proposition 2]{AC21}`). -/
theorem counterexample_prop_ac21_S_sq :
    ∀ β_tilde : ℝ, 0 < β_tilde →
      ∃ β ∈ Set.Ioo (0 : ℝ) β_tilde, ∀ q : ℝ,
        nu (N := 2) (S := 5) (n := 2) β 10 0
            (fun σ ↦ (overlap 0 1 σ - q) ^ 2) >
          16 * (5 : ℝ) ^ 2 / 2 := by
  intro β_tilde hβt
  let F : ℝ → ℝ := fun β ↦
    nu (N := 2) (S := 5) (n := 2) β 10 0 (fun σ ↦ (overlap 0 1 σ) ^ 2)
  have hcont : Continuous F := continuous_nu_beta 10 0 (fun σ ↦ (overlap 0 1 σ) ^ 2)
  have hopen : IsOpen {β : ℝ | 200 < F β} := isOpen_lt continuous_const hcont
  have hmem0 : (0 : ℝ) ∈ {β : ℝ | 200 < F β} := nu_zero_overlap_sq_gt_two_hundred
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  let β : ℝ := min (ε / 2) (β_tilde / 2)
  have hβ_pos : 0 < β := lt_min (half_pos hε) (half_pos hβt)
  have hβ_lt : β < β_tilde := (min_le_right _ _).trans_lt (half_lt_self hβt)
  have hβ_ball : β ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hβ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hFβ : 200 < F β := hball hβ_ball
  refine ⟨β, ⟨hβ_pos, hβ_lt⟩, fun q ↦ ?_⟩
  have hexp : (fun σ : Fin 2 → Config 2 5 ↦ (overlap 0 1 σ - q) ^ 2) =
      fun σ ↦ (overlap 0 1 σ) ^ 2 - 2 * q * overlap 0 1 σ + q ^ 2 := by
    ext σ; ring
  have hodd : nu (N := 2) (S := 5) (n := 2) β 10 0 (overlap 0 1) = 0 :=
    nu_overlap_eq_zero_of_ne β 10 (by decide : (0 : Fin 2) ≠ 1)
  have hval : nu (N := 2) (S := 5) (n := 2) β 10 0 (fun σ ↦ (overlap 0 1 σ - q) ^ 2) =
      F β + q ^ 2 := by
    rw [hexp, nu_add, nu_sub, nu_const_mul, nu_const, hodd]
    dsimp [F]; ring
  rw [hval]
  have h200 : (16 : ℝ) * (5 : ℝ) ^ 2 / 2 = 200 := by norm_num
  nlinarith [sq_nonneg q]

/-! ### 2. Definition 1.2 (`\label{def:q}`): Diagonal vs Off-Diagonal Swap of `p` and `q` -/

/-- Literal target overlap matrix from Definition 1.2 (`\label{def:q}`, `main.tex:187-190`),
placing `fixedPointP` off the diagonal (`k ≠ l`) and `fixedPointQ` on the diagonal (`k = l`). -/
noncomputable def literalTargetOverlap (S : ℕ) (β D h : ℝ) {n : ℕ} (k l : Fin n) : ℝ :=
  if k ≠ l then fixedPointP S β D h else fixedPointQ S β D h

theorem literalTargetOverlap_def (S : ℕ) (β D h : ℝ) {n : ℕ} (k l : Fin n) :
    literalTargetOverlap S β D h k l =
      if k ≠ l then fixedPointP S β D h else fixedPointQ S β D h := by rfl

@[simp, grind =]
theorem literalTargetOverlap_self (S : ℕ) (β D h : ℝ) {n : ℕ} (k : Fin n) :
    literalTargetOverlap S β D h k k = fixedPointQ S β D h := by
  simp [literalTargetOverlap]

@[simp, grind =]
theorem literalTargetOverlap_of_ne (S : ℕ) (β D h : ℝ) {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    literalTargetOverlap S β D h k l = fixedPointP S β D h := by
  simp [literalTargetOverlap, hkl]

private lemma rsMapQ_spin_one_zero_field_zero_q (β p : ℝ) :
    rsMapQ 1 β 0 0 (p, 0) = 0 := by
  rw [rsMapQ_def, nu0Single_def]
  have hq0 : ∀ η : ℝ,
      singleSpinQuenched (S := 1) (n := 2) β 0 0 p 0 η
        (fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1)) = 0 := by
    intro η
    let flip0 : Equiv.Perm (Fin 2 → Spin 1) :=
      { toFun := fun s r ↦ if r = 0 then -(s r) else s r
        invFun := fun s r ↦ if r = 0 then -(s r) else s r
        left_inv := fun s ↦ by ext r; by_cases hr : r = 0 <;> simp [hr]
        right_inv := fun s ↦ by ext r; by_cases hr : r = 0 <;> simp [hr] }
    have hw : ∀ (s : Fin 2 → Spin 1) (r : Fin 2),
        singleSpinWeight β 0 0 p 0 η (flip0 s r) = singleSpinWeight β 0 0 p 0 η (s r) := by
      intro s r
      by_cases hr : r = 0
      · simp [flip0, hr, singleSpinWeight_def]
      · simp [flip0, hr]
    have hsum : (∑ s : Fin 2 → Spin 1,
          (Spin.toReal (s 0) * Spin.toReal (s 1)) *
            ∏ r : Fin 2, singleSpinWeight β 0 0 p 0 η (s r)) =
        -(∑ s : Fin 2 → Spin 1,
          (Spin.toReal (s 0) * Spin.toReal (s 1)) *
            ∏ r : Fin 2, singleSpinWeight β 0 0 p 0 η (s r)) := by
      conv_lhs =>
        rw [← Equiv.sum_comp flip0]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hprod : (∏ r : Fin 2, singleSpinWeight β 0 0 p 0 η (flip0 s r)) =
          ∏ r : Fin 2, singleSpinWeight β 0 0 p 0 η (s r) :=
        Finset.prod_congr rfl fun r _ ↦ hw s r
      have h0 : flip0 s 0 = -(s 0) := rfl
      have h1 : flip0 s 1 = s 1 := rfl
      change (Spin.toReal (flip0 s 0) * Spin.toReal (flip0 s 1)) *
          (∏ r : Fin 2, singleSpinWeight β 0 0 p 0 η (flip0 s r)) = _
      rw [h0, h1, hprod, Spin.toReal_neg, neg_mul, neg_mul]
    rw [singleSpinQuenched_def, show (∑ s : Fin 2 → Spin 1,
        (Spin.toReal (s 0) * Spin.toReal (s 1)) *
          ∏ r : Fin 2, singleSpinWeight β 0 0 p 0 η (s r)) = 0 by linarith, zero_div]
  simp_rw [hq0, integral_zero]

private lemma rsMapP_spin_one_zero_field_zero_q (β p : ℝ) :
    rsMapP 1 β 0 0 (p, 0) =
      2 * Real.exp (β ^ 2 / 2 * p) / (1 + 2 * Real.exp (β ^ 2 / 2 * p)) := by
  rw [rsMapP_def, nu0Single_def]
  have hconst : ∀ η : ℝ,
      singleSpinQuenched (S := 1) (n := 1) β 0 0 p 0 η (fun s ↦ (Spin.toReal (s 0)) ^ 2) =
        2 * Real.exp (β ^ 2 / 2 * p) / (1 + 2 * Real.exp (β ^ 2 / 2 * p)) := by
    intro η
    rw [singleSpinQuenched_def, pow_one,
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Spin 1)).symm, sum_spin_one,
      singleSpinPart_def, sum_spin_one]
    have hw : ∀ t : Spin 1, singleSpinWeight β 0 0 p 0 η t =
        Real.exp ((Spin.toReal t) ^ 2 * (β ^ 2 / 2 * p)) := fun t ↦ by
      simp [singleSpinWeight_def]
    simp only [Equiv.funUnique_symm_apply, Fin.prod_univ_one, hw, Spin.toReal_bot,
      Spin.toReal_zero, Spin.toReal_top]
    norm_num
    ring
  simp_rw [hconst, integral_const, probReal_univ, one_smul]

private lemma fixedPoint_spin_one_zero_field {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde 1) :
    fixedPointQ 1 β 0 0 = 0 ∧
      fixedPointP 1 β 0 0 =
        2 * Real.exp (β ^ 2 / 2 * fixedPointP 1 β 0 0) /
          (1 + 2 * Real.exp (β ^ 2 / 2 * fixedPointP 1 β 0 0)) ∧
      2 / 3 ≤ fixedPointP 1 β 0 0 ∧
      fixedPointP 1 β 0 0 < 1 := by
  let g : ℝ → ℝ := fun p ↦ 2 * Real.exp (β ^ 2 / 2 * p) / (1 + 2 * Real.exp (β ^ 2 / 2 * p))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_
    positivity
  have hg_maps : Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro p hp
    have hexp : 0 < Real.exp (β ^ 2 / 2 * p) := Real.exp_pos _
    refine ⟨by dsimp [g]; positivity, ?_⟩
    dsimp [g]
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨p₀, hp₀_mem, hp₀_fix⟩ :=
    exists_mem_Icc_isFixedPt_of_mapsTo hg_cont zero_le_one hg_maps
  have hrs : rsMap 1 β 0 0 (p₀, 0) = (p₀, 0) := by
    rw [rsMap_def, rsMapP_spin_one_zero_field_zero_q, rsMapQ_spin_one_zero_field_zero_q]
    exact Prod.ext hp₀_fix rfl
  have heq := eq_fixedPoint_of_rsMap_eq 1 0 0 hβ0 hβ hrs
  have hp_eq : fixedPointP 1 β 0 0 = p₀ := (congrArg Prod.fst heq).symm
  have hq_eq : fixedPointQ 1 β 0 0 = 0 := (congrArg Prod.snd heq).symm
  have hfp : fixedPointP 1 β 0 0 = g (fixedPointP 1 β 0 0) := by
    rw [hp_eq]; exact hp₀_fix.symm
  have hexp_ge : 1 ≤ Real.exp (β ^ 2 / 2 * fixedPointP 1 β 0 0) := by
    rw [Real.one_le_exp_iff]
    exact mul_nonneg (by positivity) (hp_eq ▸ hp₀_mem.1)
  have hge : 2 / 3 ≤ fixedPointP 1 β 0 0 := by
    rw [hfp]; dsimp [g]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hlt : fixedPointP 1 β 0 0 < 1 := by
    rw [hfp]; dsimp [g]
    have hexp_pos : 0 < Real.exp (β ^ 2 / 2 * fixedPointP 1 β 0 0) := Real.exp_pos _
    rw [div_lt_one (by positivity)]
    linarith
  exact ⟨hq_eq, hfp, hge, hlt⟩

private lemma fixedPointP_gt_two_thirds_of_pos {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (betaTilde 1)) :
    2 / 3 < fixedPointP 1 β 0 0 := by
  obtain ⟨_, hfp, hge, _⟩ := fixedPoint_spin_one_zero_field hβ.1.le hβ.2
  have hexp_gt : 1 < Real.exp (β ^ 2 / 2 * fixedPointP 1 β 0 0) := by
    rw [Real.one_lt_exp_iff]
    have hp_pos : 0 < fixedPointP 1 β 0 0 := by linarith
    exact mul_pos (div_pos (sq_pos_of_pos hβ.1) two_pos) hp_pos
  rw [hfp, lt_div_iff₀ (by linarith)]
  linarith

private lemma nu_selfOverlap_spin_one_ge_two_thirds {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    2 / 3 ≤ nu (N := N) (S := 1) (n := 2) β 0 0 (overlap 0 0) := by
  have hov : nu (N := N) (S := 1) (n := 2) β 0 0 (overlap 0 0) =
      nu (N := N) (S := 1) (n := 2) β 0 0 (lastSpinProd hN 0 0) := by
    simpa only [mul_one] using
      nu_overlap_mul_eq_lastSpinProd_mul (S := 1) (n := 2) hN β 0 0 0 0
        (f := fun _ ↦ 1) (fun _ _ ↦ rfl)
  let e₀ : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hre : nu (N := N) (S := 1) (n := 2) β 0 0 (lastSpinProd hN 0 0) =
      nu (N := N) (S := 1) (n := 1) β 0 0 (lastSpinProd hN 0 0) := by
    rw [← nu_reindex β 0 0 e₀ (lastSpinProd hN 0 0)]
    congr 1; ext σ; simp only [Function.comp_apply, lastSpinProd_def, lastSpin_def]; rfl
  rw [hov, hre, ← nu_const (N := N) (S := 1) (n := 1) β 0 0 (2 / 3 : ℝ), nu_def, nu_def]
  refine integral_mono (integrable_quenchedExpect _ _ _ _) (integrable_quenchedExpect _ _ _ _)
    fun g ↦ ?_
  rw [quenchedExpect_const, quenchedExpect_def, pow_one,
    le_div_iff₀ (partitionFun_pos (S := 1) β 0 0 g)]
  let splitLast : Config N 1 ≃ Spin 1 × (Fin (N - 1) → Spin 1) :=
    { toFun := fun σ ↦ (σ (lastSiteIdx hN), fun i ↦ σ (Fin.castLT i (by omega)))
      invFun := fun p i ↦ if hi : i.1 < N - 1 then p.2 ⟨i.1, hi⟩ else p.1
      left_inv := fun σ ↦ by
        ext i
        by_cases hi : i.1 < N - 1
        · simp [hi]
        · have hlast : i = lastSiteIdx hN := by
            ext; have := i.2; simp [lastSiteIdx_def]; omega
          subst hlast; simp [lastSiteIdx_def]
      right_inv := fun p ↦ by ext <;> simp [lastSiteIdx_def] }
  let E1 : (Fin 1 → Config N 1) ≃ Spin 1 × (Fin (N - 1) → Spin 1) :=
    (Equiv.funUnique (Fin 1) (Config N 1)).trans splitLast
  have hham_split : ∀ (s : Spin 1) (ρ : Fin (N - 1) → Spin 1),
      gibbsWeight β 0 0 g (splitLast.symm (s, ρ)) =
        Real.exp (hamiltonianMinus hN β 0 0 g (splitLast.symm (Spin.zero 1, ρ))) *
          Real.exp (Spin.toReal s * ((β / Real.sqrt (N : ℝ)) *
            ∑ b : BondIdx N with b.1.2 = lastSiteIdx hN,
              g b * Spin.toReal (splitLast.symm (Spin.zero 1, ρ) b.1.1))) := by
    intro s ρ
    rw [gibbsWeight_def, ← hamiltonianT_one_eq_hamiltonian hN β 0 0 0 0 g 0,
      hamiltonianT_def, ← Real.exp_add]
    congr 1
    have hlast_s : splitLast.symm (s, ρ) (lastSiteIdx hN) = s := by
      simp [splitLast, lastSiteIdx_def]
    have hinit : ∀ i : Fin N, i.1 < N - 1 →
        splitLast.symm (s, ρ) i = splitLast.symm (Spin.zero 1, ρ) i := by
      intro i hi; simp [splitLast, hi]
    have hm : hamiltonianMinus hN β 0 0 g (splitLast.symm (s, ρ)) =
        hamiltonianMinus hN β 0 0 g (splitLast.symm (Spin.zero 1, ρ)) := by
      rw [hamiltonianMinus_def, hamiltonianMinus_def]
      simp only [zero_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [hinit b.1.1 (lt_trans b.2 hb), hinit b.1.2 hb]
    have hbond : (∑ b : BondIdx N with b.1.2 = lastSiteIdx hN,
          g b * Spin.toReal (splitLast.symm (s, ρ) b.1.1)) =
        ∑ b : BondIdx N with b.1.2 = lastSiteIdx hN,
          g b * Spin.toReal (splitLast.symm (Spin.zero 1, ρ) b.1.1) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hlt : b.1.1.1 < N - 1 := by
        have hlt_b : b.1.1.1 < b.1.2.1 := b.2
        rw [hb, val_lastSiteIdx] at hlt_b
        exact hlt_b
      rw [hinit b.1.1 hlt]
    rw [hm, hlast_s, hbond]
    simp
  rw [← Equiv.sum_comp E1.symm, partitionFun_def, ← Equiv.sum_comp splitLast.symm,
    Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm (f := fun (s : Spin 1) (ρ : Fin (N - 1) → Spin 1) ↦
      gibbsWeight β 0 0 g (splitLast.symm (s, ρ))),
    Finset.sum_comm (f := fun (s : Spin 1) (ρ : Fin (N - 1) → Spin 1) ↦
      lastSpinProd hN 0 0 (E1.symm (s, ρ)) * ∏ k : Fin 1, gibbsWeight β 0 0 g (E1.symm (s, ρ) k)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ _ ↦ ?_
  rw [sum_spin_one, sum_spin_one]
  have hlast_val : ∀ s : Spin 1,
      lastSpinProd hN 0 0 (E1.symm (s, ρ)) = (Spin.toReal s) ^ 2 := fun s ↦ by
    have hs0 : E1.symm (s, ρ) 0 (lastSiteIdx hN) = s := by
      change splitLast.symm (s, ρ) (lastSiteIdx hN) = s
      simp [splitLast, lastSiteIdx_def]
    rw [lastSpinProd_def, lastSpin_def, ← lastSiteIdx_def hN, hs0, sq]
  have he1 : ∀ s : Spin 1,
      (∏ k : Fin 1, gibbsWeight β 0 0 g (E1.symm (s, ρ) k)) =
        gibbsWeight β 0 0 g (splitLast.symm (s, ρ)) := fun s ↦ by
    rw [Fin.prod_univ_one]
    rfl
  simp only [hlast_val, he1, hham_split, Spin.toReal_bot, Spin.toReal_zero, Spin.toReal_top]
  push_cast
  let H₀ := Real.exp (hamiltonianMinus hN β 0 0 g (splitLast.symm (Spin.zero 1, ρ)))
  let L := (β / Real.sqrt (N : ℝ)) *
    ∑ b : BondIdx N with b.1.2 = lastSiteIdx hN,
      g b * Spin.toReal (splitLast.symm (Spin.zero 1, ρ) b.1.1)
  have hH₀ : 0 < H₀ := Real.exp_pos _
  have hge2 : 2 ≤ Real.exp L + Real.exp (-L) := exp_add_exp_neg_ge_two L
  have hsimp_l : H₀ * Real.exp (-1 * L) + H₀ * Real.exp (0 * L) + H₀ * Real.exp (1 * L) =
      H₀ * (1 + Real.exp L + Real.exp (-L)) := by
    rw [neg_one_mul, zero_mul, one_mul, Real.exp_zero]; ring
  have hsimp_r : (-1 : ℝ) ^ 2 * (H₀ * Real.exp (-1 * L)) +
      (0 : ℝ) ^ 2 * (H₀ * Real.exp (0 * L)) + (1 : ℝ) ^ 2 * (H₀ * Real.exp (1 * L)) =
      H₀ * (Real.exp L + Real.exp (-L)) := by
    rw [neg_one_mul, zero_mul, one_mul, Real.exp_zero]; ring
  change 2 / 3 * (H₀ * Real.exp (-1 * L) + H₀ * Real.exp (0 * L) + H₀ * Real.exp (1 * L)) ≤
    (-1 : ℝ) ^ 2 * (H₀ * Real.exp (-1 * L)) +
      (0 : ℝ) ^ 2 * (H₀ * Real.exp (0 * L)) + (1 : ℝ) ^ 2 * (H₀ * Real.exp (1 * L))
  rw [hsimp_l, hsimp_r]
  nlinarith

/-- Counterexample for the swapped diagonal/off-diagonal cases in Definition 1.2 (`\label{def:q}`,
`main.tex:187-190`): at `S = 1`, `D = 0`, `h = 0`, and every `β ∈ (0, betaTilde 1)`,
`fixedPointQ = 0 < 2 / 3 < fixedPointP`, so `literalTargetOverlap` assigns `0` to `R_{0, 0}`
whereas `ν(R_{0, 0}) ≥ 2 / 3` for all `N ≥ 1`, causing `N^{1/2} ν(R_{0, 0} - Q^{\mathrm{lit}})`
to diverge at rate `Ω(N^{1/2})` instead of being `0 + O(N^{-1/2})` in Theorem 1.3. -/
theorem counterexample_def_q_swapped :
    ∀ β ∈ Set.Ioo (0 : ℝ) (betaTilde 1),
      fixedPointQ 1 β 0 0 = 0 ∧
        2 / 3 < fixedPointP 1 β 0 0 ∧
        literalTargetOverlap 1 β 0 0 (0 : Fin 2) 0 = 0 ∧
        literalTargetOverlap 1 β 0 0 (0 : Fin 2) 0 ≠
          targetOverlap 1 β 0 0 (0 : Fin 2) 0 ∧
        (∀ N : ℕ, 1 ≤ N →
          2 / 3 ≤ nu (N := N) (S := 1) (n := 2) β 0 0
            (fun σ ↦ overlap 0 0 σ - literalTargetOverlap 1 β 0 0 (0 : Fin 2) 0)) ∧
        ¬ ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
          |(N : ℝ) ^ ((1 : ℝ) / 2) *
              nu (N := N) (S := 1) (n := 2) β 0 0
                (fun σ ↦ overlap 0 0 σ - literalTargetOverlap 1 β 0 0 (0 : Fin 2) 0)| ≤
            K * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
  intro β hβ
  obtain ⟨hq0, _, _, _⟩ := fixedPoint_spin_one_zero_field hβ.1.le hβ.2
  have hp_gt := fixedPointP_gt_two_thirds_of_pos hβ
  have hlit0 : literalTargetOverlap 1 β 0 0 (0 : Fin 2) 0 = 0 := by simp [hq0]
  have hne : literalTargetOverlap 1 β 0 0 (0 : Fin 2) 0 ≠
      targetOverlap 1 β 0 0 (0 : Fin 2) 0 := by
    rw [hlit0, targetOverlap_self]; linarith
  have hnu_ge : ∀ N : ℕ, 1 ≤ N →
      2 / 3 ≤ nu (N := N) (S := 1) (n := 2) β 0 0
        (fun σ ↦ overlap 0 0 σ - literalTargetOverlap 1 β 0 0 (0 : Fin 2) 0) := by
    intro N hN
    simp only [hlit0, sub_zero]
    exact nu_selfOverlap_spin_one_ge_two_thirds hN β
  refine ⟨hq0, hp_gt, hlit0, hne, hnu_ge, ?_⟩
  rintro ⟨K, hK⟩
  let N : ℕ := Nat.ceil (max K 0 * 2) + 2
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hhalf_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hN_pos _
  have hbd := hK N hN1
  have hnuN := hnu_ge N hN1
  have hprod_ge : 2 / 3 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤
      |(N : ℝ) ^ ((1 : ℝ) / 2) *
        nu (N := N) (S := 1) (n := 2) β 0 0
          (fun σ ↦ overlap 0 0 σ - literalTargetOverlap 1 β 0 0 (0 : Fin 2) 0)| := by
    rw [abs_of_nonneg (mul_nonneg hhalf_pos.le (by linarith))]
    nlinarith
  have hrpow_mul : (N : ℝ) ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hN_pos]
    norm_num
  have hrpow_sq : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
    rw [← Real.rpow_add hN_pos]
    norm_num
  have hle_K : 2 / 3 * (N : ℝ) ≤ K := by
    have hmul := mul_le_mul_of_nonneg_right (hprod_ge.trans hbd) hhalf_pos.le
    calc
      2 / 3 * (N : ℝ) = (2 / 3 * (N : ℝ) ^ ((1 : ℝ) / 2)) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [mul_assoc, hrpow_sq]
      _ ≤ (K * (N : ℝ) ^ (-(1 : ℝ) / 2)) * (N : ℝ) ^ ((1 : ℝ) / 2) := hmul
      _ = K := by rw [mul_assoc, hrpow_mul, mul_one]
  have hceil : max K 0 * 2 ≤ (Nat.ceil (max K 0 * 2) : ℝ) := Nat.le_ceil _
  have hK_le : K ≤ max K 0 := le_max_left K 0
  have hK0 : 0 ≤ max K 0 := le_max_right K 0
  have hN_cast : (N : ℝ) = (Nat.ceil (max K 0 * 2) : ℝ) + 2 := by
    dsimp [N]; push_cast; ring
  linarith

/-! ### 3. Definition 2.1 (`\label{def:basis}`): Scalar vs Site-Wise Quenched Means -/

/-- Literal self-overlap basis component from Definition 2.1 (`\label{def:basis}`,
`main.tex:316-318`) subtracting the scalar site-0 quenched second moment
`b̃ = ⟨σ_0^2⟩` instead of the site-wise averages `⟨σ_i^2⟩`. -/
noncomputable def literalBasisS1 {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (g : Disorder N)
    (σ : Fin 1 → Config N S) : ℝ :=
  (∑ i : Fin N, (Spin.toReal (σ 0 i)) ^ 2) / (N : ℝ) -
    quenchedSiteSqMean (S := S) β D h g ⟨0, hN⟩

theorem literalBasisS1_def {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (g : Disorder N) :
    literalBasisS1 hN β D h g =
      fun σ : Fin 1 → Config N S ↦
        (∑ i : Fin N, (Spin.toReal (σ 0 i)) ^ 2) / (N : ℝ) -
          quenchedSiteSqMean (S := S) β D h g ⟨0, hN⟩ := by rfl

@[simp, grind =]
theorem literalBasisS1_apply {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (g : Disorder N)
    (σ : Fin 1 → Config N S) :
    literalBasisS1 hN β D h g σ =
      (∑ i : Fin N, (Spin.toReal (σ 0 i)) ^ 2) / (N : ℝ) -
        quenchedSiteSqMean (S := S) β D h g ⟨0, hN⟩ := by rfl

private def bondThreeEquivFin3 : Fin 3 ≃ BondIdx 3 where
  toFun k := match k with
    | 0 => ⟨(0, 1), by decide⟩
    | 1 => ⟨(0, 2), by decide⟩
    | 2 => ⟨(1, 2), by decide⟩
  invFun b := if b.1.1 = 0 then (if b.1.2 = 1 then 0 else 1) else 2
  left_inv k := by fin_cases k <;> rfl
  right_inv b := by
    rcases b with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact False.elim (by change (_ : ℕ) < _ at hij; simp at hij)

private def configThreeEquiv : Config 3 1 ≃ Spin 1 × Spin 1 × Spin 1 where
  toFun τ := (τ 0, τ 1, τ 2)
  invFun p i := match i with
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2
  left_inv τ := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

/-- Counterexample for scalar `b̃ = ⟨σ_1^2⟩` in Definition 2.1 (`\label{def:basis}`,
`main.tex:313-318`): at `S = 1`, `N = 3`, `D = 0`, `h = 0`, and every `β ∈ (0, betaTilde 1)`,
there exists a disorder array `g : Disorder 3` under which `literalBasisS1` fails quenched
centering (`⟨S_1^{\mathrm{lit}}⟩_g ≠ 0`), breaking quenched basis orthogonality unless site-wise
moments `b_i, b̃_i` (as on `main.tex:913`) are used. -/
theorem counterexample_def_basis_scalar_site :
    ∀ β ∈ Set.Ioo (0 : ℝ) (betaTilde 1),
      ∃ g : Disorder 3,
        quenchedExpect (N := 3) (S := 1) (n := 1) β 0 0 g
          (literalBasisS1 (by decide : 1 ≤ 3) β 0 0 g) ≠ 0 := by
  intro β hβ
  let g : Disorder 3 := fun b ↦ if b.1.1 = 0 then 0 else 1
  refine ⟨g, ?_⟩
  let α : ℝ := β / Real.sqrt 3
  have hα_pos : 0 < α := div_pos hβ.1 (Real.sqrt_pos.mpr (by norm_num))
  have hw_eq : ∀ τ : Config 3 1,
      gibbsWeight β 0 0 g τ = Real.exp (α * Spin.toReal (τ 1) * Spin.toReal (τ 2)) := by
    intro τ
    rw [gibbsWeight_def, hamiltonian_def, ← Equiv.sum_comp bondThreeEquivFin3,
      Fin.sum_univ_three]
    simp [bondThreeEquivFin3, g, α, mul_assoc]
  let u : ℝ := Real.exp α + Real.exp (-α)
  have hu_gt : 2 < u := exp_add_exp_neg_gt_two hα_pos.ne'
  have hZ : partitionFun (N := 3) (S := 1) β 0 0 g = 3 * (5 + 2 * u) := by
    rw [partitionFun_def, ← Equiv.sum_comp configThreeEquiv.symm, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, sum_spin_one, hw_eq]
    dsimp [configThreeEquiv, u]
    simp only [Spin.toReal_bot, Spin.toReal_zero, Spin.toReal_top]
    ring_nf; simp only [Real.exp_zero]; ring
  let E1 : (Fin 1 → Config 3 1) ≃ Spin 1 × Spin 1 × Spin 1 :=
    (Equiv.funUnique (Fin 1) (Config 3 1)).trans configThreeEquiv
  have hE1 : ∀ p, E1.symm p 0 = configThreeEquiv.symm p := fun _ ↦ rfl
  have hsite0 : quenchedSiteSqMean (N := 3) (S := 1) β 0 0 g 0 = 2 / 3 := by
    rw [quenchedSiteSqMean_def, quenchedExpect_def, pow_one, hZ, ← Equiv.sum_comp E1.symm,
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, sum_spin_one, Fin.prod_univ_one, hE1, hw_eq]
    dsimp [configThreeEquiv, u]
    simp only [Spin.toReal_bot, Spin.toReal_zero, Spin.toReal_top]
    have hden_ne : (3 : ℝ) * (5 + 2 * u) ≠ 0 := by linarith
    field_simp [hden_ne]
    ring_nf; simp only [Real.exp_zero]; ring
  have hsite1 : quenchedSiteSqMean (N := 3) (S := 1) β 0 0 g 1 =
      (2 + 2 * u) / (5 + 2 * u) := by
    rw [quenchedSiteSqMean_def, quenchedExpect_def, pow_one, hZ, ← Equiv.sum_comp E1.symm,
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, sum_spin_one, Fin.prod_univ_one, hE1, hw_eq]
    dsimp [configThreeEquiv, u]
    simp only [Spin.toReal_bot, Spin.toReal_zero, Spin.toReal_top]
    have hden_ne : (5 : ℝ) + 2 * u ≠ 0 := by linarith
    field_simp [hden_ne]
    ring_nf; simp only [Real.exp_zero]; ring
  have hsite2 : quenchedSiteSqMean (N := 3) (S := 1) β 0 0 g 2 =
      (2 + 2 * u) / (5 + 2 * u) := by
    rw [quenchedSiteSqMean_def, quenchedExpect_def, pow_one, hZ, ← Equiv.sum_comp E1.symm,
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, sum_spin_one, Fin.prod_univ_one, hE1, hw_eq]
    dsimp [configThreeEquiv, u]
    simp only [Spin.toReal_bot, Spin.toReal_zero, Spin.toReal_top]
    have hden_ne : (5 : ℝ) + 2 * u ≠ 0 := by linarith
    field_simp [hden_ne]
    ring_nf; simp only [Real.exp_zero]; ring
  have hexp_lit : quenchedExpect (N := 3) (S := 1) (n := 1) β 0 0 g
      (literalBasisS1 (by decide : 1 ≤ 3) β 0 0 g) =
      (quenchedSiteSqMean (N := 3) (S := 1) β 0 0 g 0 +
        quenchedSiteSqMean (N := 3) (S := 1) β 0 0 g 1 +
        quenchedSiteSqMean (N := 3) (S := 1) β 0 0 g 2) / 3 -
      quenchedSiteSqMean (N := 3) (S := 1) β 0 0 g 0 := by
    rw [literalBasisS1_def, quenchedExpect_sub, quenchedExpect_div_const,
      quenchedExpect_finset_sum, quenchedExpect_const, Fin.sum_univ_three,
      ← quenchedSiteSqMean_def, ← quenchedSiteSqMean_def, ← quenchedSiteSqMean_def]
    norm_num
  rw [hexp_lit, hsite0, hsite1, hsite2]
  have hgt : 2 / 3 < (2 + 2 * u) / (5 + 2 * u) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  linarith

/-! ### 4. Lemma 2.2 (`\label{lem:independence}`): Converse Fails at `h = 0` -/

/-- Counterexample for the `←` direction of Lemma 2.2 (`\label{lem:independence}`,
`main.tex:330-334`) at standing parameter `h = 0`: for `S = 1`, `N = 2`, `n = 2`, `D = 0`,
`h = 0`, and every `β ∈ (0, betaTilde 1)`, `(S_0, T_0)` and `(S, T)` satisfy
`BasisIdx.isCorrelatedPair`, yet quenched spin-flip symmetry forces `b_i = ⟨σ_i⟩_g = 0` for all
`g`, so `T_0 = 0`, `T = -q` is constant, and both covariances under `jointGibbsMeasure` vanish. -/
theorem counterexample_lem_independence_converse :
    ∀ β ∈ Set.Ioo (0 : ℝ) (betaTilde 1),
      rsMap 1 β 0 0 (fixedPointP 1 β 0 0, fixedPointQ 1 β 0 0) =
          (fixedPointP 1 β 0 0, fixedPointQ 1 β 0 0) ∧
        BasisIdx.isCorrelatedPair (.sk (0 : Fin 2)) (.tk (0 : Fin 2)) ∧
        BasisIdx.isCorrelatedPair (.s : BasisIdx 2) (.t : BasisIdx 2) ∧
        covariance
            (fun z : JointSpace 2 1 2 ↦
              basisEvalGen (N := 2) (S := 1) β 0 0
                (fixedPointP 1 β 0 0) (fixedPointQ 1 β 0 0) (.sk 0) z.1 z.2)
            (fun z : JointSpace 2 1 2 ↦
              basisEvalGen (N := 2) (S := 1) β 0 0
                (fixedPointP 1 β 0 0) (fixedPointQ 1 β 0 0) (.tk 0) z.1 z.2)
            (jointGibbsMeasure 2 1 2 β 0 0) = 0 ∧
        covariance
            (fun z : JointSpace 2 1 2 ↦
              basisEvalGen (N := 2) (S := 1) β 0 0
                (fixedPointP 1 β 0 0) (fixedPointQ 1 β 0 0) .s z.1 z.2)
            (fun z : JointSpace 2 1 2 ↦
              basisEvalGen (N := 2) (S := 1) β 0 0
                (fixedPointP 1 β 0 0) (fixedPointQ 1 β 0 0) .t z.1 z.2)
            (jointGibbsMeasure 2 1 2 β 0 0) = 0 := by
  intro β hβ
  have hrs := rsMap_fixedPoint 1 0 0 hβ.1.le hβ.2
  have hc1 : BasisIdx.isCorrelatedPair (.sk (0 : Fin 2)) (.tk (0 : Fin 2)) := by
    rw [BasisIdx.isCorrelatedPair_def]; exact Or.inl ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  have hc2 : BasisIdx.isCorrelatedPair (.s : BasisIdx 2) (.t : BasisIdx 2) := by
    rw [BasisIdx.isCorrelatedPair_def]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have htk0 : (fun z : JointSpace 2 1 2 ↦
      basisEvalGen (N := 2) (S := 1) β 0 0
        (fixedPointP 1 β 0 0) (fixedPointQ 1 β 0 0) (.tk 0) z.1 z.2) = 0 := by
    ext ⟨g, σ⟩
    simp [basisEvalGen_tk, basisTk_def, quenchedSiteMean_zero_field]
  have ht_const : (fun z : JointSpace 2 1 2 ↦
      basisEvalGen (N := 2) (S := 1) β 0 0
        (fixedPointP 1 β 0 0) (fixedPointQ 1 β 0 0) .t z.1 z.2) =
      fun _ ↦ -fixedPointQ 1 β 0 0 := by
    ext ⟨g, σ⟩
    simp [basisEvalGen_t, basisTGen_def, quenchedSiteMean_zero_field]
  refine ⟨hrs, hc1, hc2, ?_, ?_⟩
  · rw [htk0, covariance_zero_right]
  · rw [ht_const, covariance_const_right]

/-! ### 5. Remark 3.5 (`\label{derivative-2}`): Set-Brace Parity and `+ R_{n, f}` Sign -/

/-- Literal set-brace replica-pair sign `(-1)^{|{a, b} ∩ [n]|}` from Remark 3.5
(`main.tex:580-581`), which evaluates to `-1` on diagonal pairs `a = b` with `a < n`. -/
def literalSetSign (n : ℕ) {m : ℕ} (a b : Fin m) : ℝ :=
  (-1 : ℝ) ^ (({a, b} : Finset (Fin m)).filter (fun x ↦ x.1 < n)).card

theorem literalSetSign_def (n : ℕ) {m : ℕ} (a b : Fin m) :
    literalSetSign n a b =
      (-1 : ℝ) ^ (({a, b} : Finset (Fin m)).filter (fun x ↦ x.1 < n)).card := by rfl

/-- Literal right-hand side of `\label{derivative-2}` (`main.tex:585, 589`), combining the
set-brace sign `literalSetSign` with `+ R_{n, f}` instead of `- R_{n, f}`. -/
noncomputable def literalDerivativeTwoRHS {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) : ℝ :=
  (β ^ 2 / 2) * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), literalSetSign n a b *
      nuT hN β D h p q t (fun σ : Fin (4 * n) → Config N S ↦
        lastSpinProd hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
            (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b)) σ *
          (overlapMinus hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
              (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b)) σ -
            targetOverlapGen p q
              (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
              (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b))) *
          f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n))) +
    (β ^ 2 / 2) * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), literalSetSign n a b *
      nuT hN β D h p q t (fun σ : Fin (4 * n) → Config N S ↦
        lastSpinProd hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
            (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b)) σ *
          (overlapMinus hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
              (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b)) σ -
            targetOverlapGen p q
              (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
              (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b))) *
          f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n)))

theorem literalDerivativeTwoRHS_def {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    literalDerivativeTwoRHS hN β D h p q t f =
      (β ^ 2 / 2) * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), literalSetSign n a b *
          nuT hN β D h p q t (fun σ : Fin (4 * n) → Config N S ↦
            lastSpinProd hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
                (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b)) σ *
              (overlapMinus hN
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b)) σ -
                targetOverlapGen p q
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b))) *
              f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n))) +
        (β ^ 2 / 2) * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), literalSetSign n a b *
          nuT hN β D h p q t (fun σ : Fin (4 * n) → Config N S ↦
            lastSpinProd hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
                (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b)) σ *
              (overlapMinus hN
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b)) σ -
                targetOverlapGen p q
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b))) *
              f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n))) := by rfl

private lemma spin_one_toReal_pow_four (s : Spin 1) :
    (Spin.toReal s) ^ 2 * (Spin.toReal s) ^ 2 = (Spin.toReal s) ^ 2 := by
  have h1 := s.2.1; have h2 := s.2.2
  rw [Spin.toReal_mk s.1 s.2]
  rcases (by omega : s.1 = -1 ∨ s.1 = 0 ∨ s.1 = 1) with hs | hs | hs <;> simp [hs]

private lemma nu0Single_zero_field_zero_q_odd {n : ℕ} (β p : ℝ) (r₀ : Fin n)
    {F : (Fin n → Spin 1) → ℝ}
    (hodd : ∀ s : Fin n → Spin 1, F (fun r ↦ if r = r₀ then -(s r) else s r) = -F s) :
    nu0Single (S := 1) (n := n) β 0 0 p 0 F = 0 := by
  rw [nu0Single_def]
  have hq : ∀ η : ℝ, singleSpinQuenched (S := 1) (n := n) β 0 0 p 0 η F = 0 := fun η ↦ by
    let fl : Equiv.Perm (Fin n → Spin 1) :=
      { toFun := fun s r ↦ if r = r₀ then -(s r) else s r
        invFun := fun s r ↦ if r = r₀ then -(s r) else s r
        left_inv := fun s ↦ by ext r; by_cases hr : r = r₀ <;> simp [hr]
        right_inv := fun s ↦ by ext r; by_cases hr : r = r₀ <;> simp [hr] }
    have hsum : (∑ s : Fin n → Spin 1, F s * ∏ r : Fin n, singleSpinWeight β 0 0 p 0 η (s r)) =
        -(∑ s : Fin n → Spin 1, F s * ∏ r : Fin n, singleSpinWeight β 0 0 p 0 η (s r)) := by
      conv_lhs => rw [← Equiv.sum_comp fl]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hp : (∏ r : Fin n, singleSpinWeight β 0 0 p 0 η (fl s r)) =
          ∏ r : Fin n, singleSpinWeight β 0 0 p 0 η (s r) :=
        Finset.prod_congr rfl fun r _ ↦ by
          by_cases hr : r = r₀ <;> simp [fl, hr, singleSpinWeight_def]
      change F (fun r ↦ if r = r₀ then -(s r) else s r) *
        (∏ r : Fin n, singleSpinWeight β 0 0 p 0 η (fl s r)) = _
      rw [hodd s, hp, neg_mul]
    rw [singleSpinQuenched_def, show (∑ s : Fin n → Spin 1,
      F s * ∏ r : Fin n, singleSpinWeight β 0 0 p 0 η (s r)) = 0 by linarith, zero_div]
  simp_rw [hq, integral_zero]

/-- Counterexample for the set-brace parity and `+ R_{n, f}` sign in Remark 3.5
(`\label{derivative-2}`, `main.tex:580-589`): at `S = 1`, `N = 2`, `n = 1`, `D = 0`, `h = 0`,
and every `β ∈ (0, betaTilde 1)`, `literalSetSign 1 0 0 = -1 ≠ replicaSign 1 0 0`, and for
`f = lastSpinProd _ 0 0` there exists `t ∈ (0, 1)` where `d/dt ν_t(f)` differs from
`literalDerivativeTwoRHS`. -/
theorem counterexample_derivative_two_set_sign :
    literalSetSign 1 (0 : Fin 2) 0 = -1 ∧
      literalSetSign 1 (0 : Fin 2) 0 ≠ replicaSign 1 (0 : Fin 2) 0 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) (betaTilde 1),
        ∃ t ∈ Set.Ioo (0 : ℝ) 1,
          deriv (fun s ↦
              nuT (N := 2) (S := 1) (n := 1) (by decide : 1 ≤ 2) β 0 0
                (fixedPointP 1 β 0 0) (fixedPointQ 1 β 0 0) s
                (lastSpinProd (by decide : 1 ≤ 2) 0 0)) t ≠
            literalDerivativeTwoRHS (N := 2) (S := 1) (n := 1) (by decide : 1 ≤ 2) β 0 0
              (fixedPointP 1 β 0 0) (fixedPointQ 1 β 0 0) t
              (lastSpinProd (by decide : 1 ≤ 2) 0 0) := by
  have hs00 : literalSetSign 1 (0 : Fin 2) 0 = -1 := by
    rw [literalSetSign_def,
      show (({0, 0} : Finset (Fin 2)).filter (fun x ↦ x.1 < 1)).card = 1 by decide]
    norm_num
  have hsne : literalSetSign 1 (0 : Fin 2) 0 ≠ replicaSign 1 (0 : Fin 2) 0 := by
    rw [hs00, replicaSign_def]; norm_num
  refine ⟨hs00, hsne, fun β hβ ↦ ?_⟩
  have hN : 1 ≤ 2 := by decide
  let p : ℝ := fixedPointP 1 β 0 0
  obtain ⟨hq0, _, _, hp_lt1⟩ := fixedPoint_spin_one_zero_field hβ.1.le hβ.2
  have hp_gt : 2 / 3 < p := fixedPointP_gt_two_thirds_of_pos hβ
  let f : (Fin 1 → Config 2 1) → ℝ := lastSpinProd hN 0 0
  rw [hq0]
  let e4 : Fin 1 ↪ Fin 4 := Fin.castLEEmb (by decide : 1 ≤ 4)
  let T0 : Fin 4 → Fin 4 → ℝ := fun r₁ r₂ ↦
    nuT hN β 0 0 p 0 0 (fun σ : Fin 4 → Config 2 1 ↦
      lastSpinProd hN r₁ r₂ σ * (overlapMinus hN r₁ r₂ σ - targetOverlapGen p 0 r₁ r₂) *
        f (σ ∘ e4))
  let M₀ : ℝ := nuT hN β 0 0 p 0 0 (fun σ : Fin 1 → Config 2 1 ↦ overlapMinus hN 0 0 σ - p)
  have hM₀_neg : M₀ < 0 := by
    have hpt : ∀ σ : Fin 1 → Config 2 1, overlapMinus hN 0 0 σ - p ≤ 1 / 2 - p := fun σ ↦ by
      rw [overlapMinus_eq_sum_init hN 0 0 σ, Fin.sum_univ_one]
      have hsq := Spin.toReal_sq_le (σ 0 0)
      have h0 : Fin.castLT (0 : Fin 1) (by omega : (0 : Fin 1).1 < 2) = (0 : Fin 2) := rfl
      rw [h0]
      simp only [Nat.cast_one, sq] at hsq
      push_cast; linarith
    have hle := (nuT_mono hN β 0 0 p 0 0 hpt).trans_eq (nuT_const hN β 0 0 p 0 0 (1 / 2 - p))
    linarith
  have hT0_factor : ∀ r₁ r₂ : Fin 4, T0 r₁ r₂ =
      nu0Single (S := 1) (n := 4) β 0 0 p 0
          (fun s ↦ Spin.toReal (s r₁) * Spin.toReal (s r₂) * (Spin.toReal (s 0)) ^ 2) *
        nuT hN β 0 0 p 0 0
          (fun σ : Fin 4 → Config 2 1 ↦ overlapMinus hN r₁ r₂ σ - targetOverlapGen p 0 r₁ r₂) := by
    intro r₁ r₂
    have hf_eq : (fun σ : Fin 4 → Config 2 1 ↦
        lastSpinProd hN r₁ r₂ σ * (overlapMinus hN r₁ r₂ σ - targetOverlapGen p 0 r₁ r₂) *
          f (σ ∘ e4)) =
        fun σ ↦ (fun s : Fin 4 → Spin 1 ↦
            Spin.toReal (s r₁) * Spin.toReal (s r₂) * (Spin.toReal (s 0)) ^ 2)
          (fun r ↦ σ r (lastSiteIdx hN)) *
          (overlapMinus hN r₁ r₂ σ - targetOverlapGen p 0 r₁ r₂) := by
      ext σ
      have he40 : e4 0 = 0 := rfl
      simp only [f, Function.comp_apply, he40, lastSpinProd_def, lastSpin_def, ← lastSiteIdx_def hN,
        sq]
      ring
    dsimp [T0]
    rw [hf_eq]
    exact nuT_zero_lastSpin_mul_eq (S := 1) (n := 4) hN β 0 0 p 0
      (fun s : Fin 4 → Spin 1 ↦ Spin.toReal (s r₁) * Spin.toReal (s r₂) * (Spin.toReal (s 0)) ^ 2)
      (fun σ : Fin 4 → Config 2 1 ↦ overlapMinus hN r₁ r₂ σ - targetOverlapGen p 0 r₁ r₂)
      fun σ τ hst ↦ by
        simp only [overlapMinus_eq_sum_init hN r₁ r₂]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hst r₁ _ i.isLt, hst r₂ _ i.isLt]
  have hT0_ne : ∀ {r₁ r₂ : Fin 4}, r₁ ≠ r₂ → T0 r₁ r₂ = 0 := by
    intro r₁ r₂ hne
    rw [hT0_factor r₁ r₂]
    let rStar : Fin 4 := if r₁ = 0 then r₂ else r₁
    have hr0 : rStar ≠ 0 := by
      by_cases h10 : r₁ = 0
      · subst h10; simp [rStar, hne.symm]
      · simp [rStar, h10]
    have hzero : nu0Single (S := 1) (n := 4) β 0 0 p 0
        (fun s ↦ Spin.toReal (s r₁) * Spin.toReal (s r₂) * (Spin.toReal (s 0)) ^ 2) = 0 := by
      refine nu0Single_zero_field_zero_q_odd β p rStar fun s ↦ ?_
      dsimp only
      have h0_same : (if (0 : Fin 4) = rStar then -(s 0) else s 0) = s 0 := by simp [hr0.symm]
      rw [h0_same]
      by_cases h10 : r₁ = 0
      · subst h10
        have hrS : rStar = r₂ := by simp [rStar]
        rw [hrS]
        simp [hne, Spin.toReal_neg]
      · have hrS : rStar = r₁ := by simp [rStar, h10]
        rw [hrS]
        simp [hne.symm, Spin.toReal_neg]
    rw [hzero, zero_mul]
  have hp_eq : nu0Single (S := 1) (n := 1) β 0 0 p 0
      (fun s ↦ (Spin.toReal (s 0)) ^ 2) = p := by
    have h := fixedPointP_eq 1 0 0 hβ.1.le hβ.2
    rw [hq0] at h
    exact h
  have hG_diag : ∀ r : Fin 4,
      nuT hN β 0 0 p 0 0
        (fun σ : Fin 4 → Config 2 1 ↦ overlapMinus hN r r σ - targetOverlapGen p 0 r r) = M₀ := by
    intro r
    let er : Fin 1 ↪ Fin 4 := ⟨fun _ ↦ r, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    dsimp [M₀]
    rw [targetOverlapGen_self, ← nuT_reindex hN β 0 0 p 0 0 er
      (fun σ : Fin 1 → Config 2 1 ↦ overlapMinus hN 0 0 σ - p)]
    congr 1; ext σ
    simp only [overlapMinus_eq_sum_init hN, Function.comp_apply]; rfl
  have hT0_00 : T0 0 0 = p * M₀ := by
    rw [hT0_factor 0 0, hG_diag 0]
    congr 1
    let e0 : Fin 1 ↪ Fin 4 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have hfn : (fun s : Fin 4 → Spin 1 ↦
        Spin.toReal (s 0) * Spin.toReal (s 0) * (Spin.toReal (s 0)) ^ 2) =
        fun s ↦ (Spin.toReal ((s ∘ e0) 0)) ^ 2 := by
      ext s
      rw [← sq, spin_one_toReal_pow_four]; rfl
    rw [hfn, nu0Single_reindex β 0 0 p 0 e0 (fun s : Fin 1 → Spin 1 ↦ (Spin.toReal (s 0)) ^ 2)]
    exact hp_eq
  have hT0_rr : ∀ {r : Fin 4}, r ≠ 0 → T0 r r = p ^ 2 * M₀ := by
    intro r hr
    rw [hT0_factor r r, hG_diag r]
    congr 1
    let e0 : Fin 1 ↪ Fin 4 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    let er : Fin 1 ↪ Fin 4 := ⟨fun _ ↦ r, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have hdisj : ∀ i j : Fin 1, er i ≠ e0 j := fun _ _ h ↦ hr h
    have hq_const : ∀ {m : ℕ} (F : (Fin m → Spin 1) → ℝ) (η : ℝ),
        singleSpinQuenched (S := 1) (n := m) β 0 0 p 0 η F =
          singleSpinQuenched (S := 1) (n := m) β 0 0 p 0 0 F := fun F η ↦ by
      have hw : ∀ s : Spin 1, singleSpinWeight β 0 0 p 0 η s = singleSpinWeight β 0 0 p 0 0 s :=
        fun s ↦ by simp [singleSpinWeight_def]
      simp only [singleSpinQuenched_def, singleSpinPart_def, hw]
    have hnu_c : ∀ {m : ℕ} (F : (Fin m → Spin 1) → ℝ),
        nu0Single (S := 1) (n := m) β 0 0 p 0 F =
          singleSpinQuenched (S := 1) (n := m) β 0 0 p 0 0 F := fun F ↦ by
      rw [nu0Single_def]; simp_rw [hq_const F, integral_const, probReal_univ, one_smul]
    have hp_c : singleSpinQuenched (S := 1) (n := 1) β 0 0 p 0 0
        (fun s ↦ (Spin.toReal (s 0)) ^ 2) = p := by
      rw [← hnu_c]; exact hp_eq
    rw [hnu_c]
    have hsp := singleSpinQuenched_mul_of_disjoint (S := 1) β 0 0 p 0 0 er e0 hdisj
      (fun s : Fin 1 → Spin 1 ↦ (Spin.toReal (s 0)) ^ 2)
      (fun s : Fin 1 → Spin 1 ↦ (Spin.toReal (s 0)) ^ 2)
    have hfeq : (fun s : Fin 4 → Spin 1 ↦
        Spin.toReal (s r) * Spin.toReal (s r) * (Spin.toReal (s 0)) ^ 2) =
        fun s ↦ (Spin.toReal ((s ∘ er) 0)) ^ 2 * (Spin.toReal ((s ∘ e0) 0)) ^ 2 := by
      ext s; simp only [Function.comp_apply, sq]; rfl
    rw [hfeq, hsp, hp_c, sq]
  have htrue0 : nuTDerivGen hN β 0 0 p 0 0 f = (β ^ 2 / 2) * (p - p ^ 2) * M₀ := by
    rw [nuTDerivGen_eq_sum_replicaSign hN β 0 0 p 0 0 f]
    change (β ^ 2 / 2) * ∑ a : Fin 2, ∑ b : Fin 2, replicaSign 1 a b *
      (T0 (Fin.cast rfl (Fin.castAdd 2 a)) (Fin.cast rfl (Fin.castAdd 2 b)) -
        T0 (Fin.cast rfl (Fin.natAdd 2 a)) (Fin.cast rfl (Fin.natAdd 2 b))) = _
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hr00 : replicaSign 1 (0 : Fin 2) 0 = 1 := by simp [replicaSign_def]
    have hr01 : replicaSign 1 (0 : Fin 2) 1 = -1 := by simp [replicaSign_def]
    have hr10 : replicaSign 1 (1 : Fin 2) 0 = -1 := by simp [replicaSign_def]
    have hr11 : replicaSign 1 (1 : Fin 2) 1 = 1 := by simp [replicaSign_def]
    change (β ^ 2 / 2) * ((replicaSign 1 (0 : Fin 2) 0 * (T0 0 0 - T0 2 2) +
        replicaSign 1 (0 : Fin 2) 1 * (T0 0 1 - T0 2 3)) +
      (replicaSign 1 (1 : Fin 2) 0 * (T0 1 0 - T0 3 2) +
        replicaSign 1 (1 : Fin 2) 1 * (T0 1 1 - T0 3 3))) = _
    rw [hr00, hr01, hr10, hr11, hT0_00, hT0_rr (by decide : (1 : Fin 4) ≠ 0),
      hT0_rr (by decide : (2 : Fin 4) ≠ 0), hT0_rr (by decide : (3 : Fin 4) ≠ 0),
      hT0_ne (by decide : (0 : Fin 4) ≠ 1), hT0_ne (by decide : (1 : Fin 4) ≠ 0),
      hT0_ne (by decide : (2 : Fin 4) ≠ 3), hT0_ne (by decide : (3 : Fin 4) ≠ 2)]
    ring
  have hlit0 : literalDerivativeTwoRHS hN β 0 0 p 0 0 f = (β ^ 2 / 2) * (p ^ 2 - p) * M₀ := by
    rw [literalDerivativeTwoRHS_def hN β 0 0 p 0 0 f]
    change (β ^ 2 / 2) * (∑ a : Fin 2, ∑ b : Fin 2, literalSetSign 1 a b *
        T0 (Fin.cast rfl (Fin.natAdd 2 a)) (Fin.cast rfl (Fin.natAdd 2 b))) +
      (β ^ 2 / 2) * (∑ a : Fin 2, ∑ b : Fin 2, literalSetSign 1 a b *
        T0 (Fin.cast rfl (Fin.castAdd 2 a)) (Fin.cast rfl (Fin.castAdd 2 b))) = _
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hl01 : literalSetSign 1 (0 : Fin 2) 1 = -1 := by
      rw [literalSetSign_def,
        show (({0, 1} : Finset (Fin 2)).filter (fun x ↦ x.1 < 1)).card = 1 by decide]
      norm_num
    have hl10 : literalSetSign 1 (1 : Fin 2) 0 = -1 := by
      rw [literalSetSign_def,
        show (({1, 0} : Finset (Fin 2)).filter (fun x ↦ x.1 < 1)).card = 1 by decide]
      norm_num
    have hl11 : literalSetSign 1 (1 : Fin 2) 1 = 1 := by
      rw [literalSetSign_def,
        show (({1, 1} : Finset (Fin 2)).filter (fun x ↦ x.1 < 1)).card = 0 by decide]
      norm_num
    change (β ^ 2 / 2) * ((literalSetSign 1 (0 : Fin 2) 0 * T0 2 2 +
          literalSetSign 1 (0 : Fin 2) 1 * T0 2 3) +
        (literalSetSign 1 (1 : Fin 2) 0 * T0 3 2 +
          literalSetSign 1 (1 : Fin 2) 1 * T0 3 3)) +
      (β ^ 2 / 2) * ((literalSetSign 1 (0 : Fin 2) 0 * T0 0 0 +
          literalSetSign 1 (0 : Fin 2) 1 * T0 0 1) +
        (literalSetSign 1 (1 : Fin 2) 0 * T0 1 0 +
          literalSetSign 1 (1 : Fin 2) 1 * T0 1 1)) = _
    rw [hs00, hl01, hl10, hl11, hT0_00, hT0_rr (by decide : (1 : Fin 4) ≠ 0),
      hT0_rr (by decide : (2 : Fin 4) ≠ 0), hT0_rr (by decide : (3 : Fin 4) ≠ 0),
      hT0_ne (by decide : (0 : Fin 4) ≠ 1), hT0_ne (by decide : (1 : Fin 4) ≠ 0),
      hT0_ne (by decide : (2 : Fin 4) ≠ 3), hT0_ne (by decide : (3 : Fin 4) ≠ 2)]
    ring
  have hne0 : nuTDerivGen hN β 0 0 p 0 0 f ≠ literalDerivativeTwoRHS hN β 0 0 p 0 0 f := by
    rw [htrue0, hlit0]
    intro heq
    have hdiff : β ^ 2 * (p * (1 - p)) * (-M₀) = 0 := by linarith
    have hpos : 0 < β ^ 2 * (p * (1 - p)) * (-M₀) :=
      mul_pos (mul_pos (sq_pos_of_pos hβ.1) (mul_pos (by linarith) (by linarith))) (by linarith)
    linarith
  have hc_lhs : Continuous (fun t : ℝ ↦ nuTDerivGen hN β 0 0 p 0 t f) :=
    continuous_nuTDerivGen hN β 0 0 p 0 f
  have hc_rhs : Continuous (fun t : ℝ ↦ literalDerivativeTwoRHS hN β 0 0 p 0 t f) := by
    simp_rw [literalDerivativeTwoRHS_def]
    have hc_nuT := @continuous_nuT 2 1
    fun_prop
  have hopen : IsOpen {t : ℝ | nuTDerivGen hN β 0 0 p 0 t f ≠
      literalDerivativeTwoRHS hN β 0 0 p 0 t f} := (isClosed_eq hc_lhs hc_rhs).isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hne0
  let t₀ : ℝ := min (ε / 2) (1 / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hε) (by norm_num)
  have ht₀_lt1 : t₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨t₀, ⟨ht₀_pos, ht₀_lt1⟩, ?_⟩
  rw [deriv_nuT_gen hN β 0 0 p 0 le_rfl ⟨ht₀_pos, ht₀_lt1⟩ f]
  exact hball ht₀_ball


end Papers.arxiv_2312_15774
