module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajicek, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v3, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10617.PseudoSolutionBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Complex.Exponential
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Transcendental.Lindemann.Theorem

/-!
# Section 3 (Part 3): Minimal-Accuracy Applications and Open Problem 3.5

This module completes Section 3 (*Pseudo-solutions*) of Jan Krajicek,
*"Extended Nullstellensatz proof systems"* (`arXiv:2301.10617v3`):

1. **Sharp minimal-accuracy bound $h \le 2 p \lceil\log_2 S\rceil$ (`minimal_accuracy_le_clog`)
   and exact $e^{h/p} \ge S^2$ specializations (`no_pseudoSolution_of_ens_minimal_h`,
   `no_pseudoSolution_of_uens_minimal_h`)** (Theorem 3.2 Part 2 & Eq. (6)): uses
   Lindemann–Weierstrass (`TauCeti.linearIndependent_exp`) to show $S^2 \le e^{h/p}$ is strict for
   $h, p, S \ge 1$, and handles $S = 0, 1$ directly via soundness on degree-truncated systems.
2. **Open Problem 3.5** (`Problem_15_1_23d`, `problem_15_1_23d_def`) requiring explicit
   unsolvability (`IsUnsolvable (F n)`), variable nonemptiness (`1 ≤ N n`), Boolean axioms,
   polynomial growth bounds Eq. (2) for `n ≥ 2`, and base-2 logarithms (`Real.logb 2`).
3. **Base-2 logarithm verification** (`errata_2_natural_log_insufficient`) confirming why the
   base-2 logarithm convention declared in Section 1 (`Nat.clog 2 S`) is necessary for binary
   search in Theorem 3.2, as natural-logarithm depth `⌈ln S⌉` is insufficient at $S = 16$.

## Main declarations

- `Papers.arxiv_2301_10617.minimal_accuracy_le_clog`,
  `Papers.arxiv_2301_10617.no_pseudoSolution_of_ens_minimal_h`,
  `Papers.arxiv_2301_10617.no_pseudoSolution_of_uens_minimal_h`.
- `Papers.arxiv_2301_10617.Problem_15_1_23d`,
  `Papers.arxiv_2301_10617.problem_15_1_23d_def`.
- `Papers.arxiv_2301_10617.errata_2_natural_log_insufficient`.

## Source correspondence

- `main.tex` (Theorem 3.2 Part 2, Eq. (6)):
  `minimal_accuracy_le_clog`, `no_pseudoSolution_of_ens_minimal_h`,
  `no_pseudoSolution_of_uens_minimal_h`.
- `main.tex` (Problem 3.5):
  `Problem_15_1_23d`, `problem_15_1_23d_def`.
-/

public section

namespace Papers.arxiv_2301_10617

open ProofComplexity

section Helpers

private lemma false_of_nsRefutation_empty_ext' {p d : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} {R_vars : Finset τ}
    {E_set : Finset (MvPolynomial (σ ⊕ τ) (ZMod p))} (hE_empty : E_set = ∅)
    (L : let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
      NSRefutation (F.image (MvPolynomial.rename Sum.inl) ∪ E_set ∪ extFieldAxioms p R_vars))
    (hdeg : L.degree ≤ d) (ω : Design (ZMod p) F d) : False := by
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  dsimp only at L
  let b0 : τ → ZMod p := fun _ ↦ 0
  let S_all : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) :=
    F.image (MvPolynomial.rename Sum.inl) ∪ E_set ∪ extFieldAxioms p R_vars
  have h1 := congrArg (evalRight (σ := σ) b0) L.sum_eq_one
  simp only [map_one, map_sum] at h1
  have hsum_S_all : ∑ q ∈ S_all, evalRight b0 (L.coeff q * q) = 1 := h1
  have hdeg_each : ∀ q ∈ S_all, (evalRight b0 (L.coeff q * q)).totalDegree ≤ d := fun q hq ↦
    (totalDegree_evalRight_le b0 _).trans ((L.totalDegree_coeff_mul_le hq).trans hdeg)
  have heval_one : ω.eval (∑ q ∈ S_all, evalRight b0 (L.coeff q * q)) = 1 := by
    rw [hsum_S_all, ω.eval_one]
  rw [ω.eval_sum S_all _ hdeg_each] at heval_one
  have hsum_zero : ∑ q ∈ S_all, ω.eval (evalRight b0 (L.coeff q * q)) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rcases Finset.mem_union.mp hq with hFE | hR
    · rcases Finset.mem_union.mp hFE with hF | hE
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
        have hd_q := hdeg_each _ hq
        rw [map_mul, evalRight_rename_inl] at hd_q ⊢
        exact ω.eval_mul_of_mem_right _ hf hd_q
      · rw [hE_empty] at hE; exact False.elim (Finset.notMem_empty q hE)
    · obtain ⟨r, _, rfl⟩ := mem_extFieldAxioms_iff.mp hR
      have hax0 : evalRight (σ := σ) b0 (fieldAxiom p (Sum.inr r)) = 0 := by
        rw [fieldAxiom_def, map_sub, map_pow, evalRight_X_inr, ← map_pow, ZMod.pow_card, sub_self]
      simp [hax0, ω.eval_zero]
  rw [hsum_zero] at heval_one
  exact zero_ne_one heval_one

private lemma polyTree_exists_finset_eval_mem {R : Type*} [CommRing R] [Fintype R]
    {σ α : Type*} {d k : ℕ}
    {T : PolyTree R σ d α} (hT : T.HeightLE k) :
    ∃ S : Finset α, S.card ≤ (Fintype.card R) ^ k ∧
      ∀ φ : MvPolynomial.restrictTotalDegree σ R d → R, T.eval φ ∈ S := by
  classical
  induction T generalizing k with
  | leaf a =>
    refine ⟨{a}, ?_, fun _ ↦ Finset.mem_singleton_self a⟩
    rw [Finset.card_singleton]
    exact Nat.one_le_pow k (Fintype.card R) Fintype.card_pos
  | branch q ch ih =>
    cases k with
    | zero => exact False.elim (PolyTree.not_heightLE_zero_branch q ch hT)
    | succ k' =>
      have hex : ∀ v : R, ∃ S : Finset α, S.card ≤ (Fintype.card R) ^ k' ∧
          ∀ φ : MvPolynomial.restrictTotalDegree σ R d → R, (ch v).eval φ ∈ S :=
        fun v ↦ ih v (hT v)
      let S_fn : R → Finset α := fun v ↦ Classical.choose (hex v)
      refine ⟨Finset.univ.biUnion S_fn, ?_, fun φ ↦ ?_⟩
      · refine Finset.card_biUnion_le.trans ?_
        calc (∑ v : R, (S_fn v).card) ≤ ∑ _v : R, (Fintype.card R) ^ k' :=
              Finset.sum_le_sum fun v _ ↦ (Classical.choose_spec (hex v)).1
          _ = Fintype.card R * (Fintype.card R) ^ k' := by simp
          _ = (Fintype.card R) ^ (k' + 1) := (pow_succ' _ _).symm
      · rw [PolyTree.eval_branch]
        exact Finset.mem_biUnion.mpr
          ⟨φ q, Finset.mem_univ _, (Classical.choose_spec (hex (φ q))).2 φ⟩

private lemma sq_lt_exp_of_sq_le_exp {p h S : ℕ} [Fact p.Prime]
    (hh : 1 ≤ h) (_hS : 1 ≤ S)
    (hle : (S : ℝ) ^ 2 ≤ Real.exp ((h : ℝ) / (p : ℝ))) :
    (S : ℝ) ^ 2 < Real.exp ((h : ℝ) / (p : ℝ)) := by
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    let q : ℚ := (h : ℚ) / (p : ℚ)
    have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hh_pos : (0 : ℚ) < h := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hh)
    have hq_ne : q ≠ 0 := div_ne_zero hh_pos.ne' hp_pos.ne'
    let u : Bool → integralClosure ℚ ℂ := fun b ↦
      if b then algebraMap ℚ (integralClosure ℚ ℂ) q else 0
    have hval_false : algebraMap (integralClosure ℚ ℂ) ℂ (u false) = 0 := by
      simp [u]
    have hval_true : algebraMap (integralClosure ℚ ℂ) ℂ (u true) = algebraMap ℚ ℂ q := by
      simp [u, ← IsScalarTower.algebraMap_apply ℚ (integralClosure ℚ ℂ) ℂ]
    have u_inj : u.Injective := by
      intro b₁ b₂ hb
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have hC := congrArg (algebraMap (integralClosure ℚ ℂ) ℂ) hb
        rw [hval_false, hval_true] at hC
        exact hq_ne ((algebraMap ℚ ℂ).injective (by simpa using hC.symm))
      · exfalso
        have hC := congrArg (algebraMap (integralClosure ℚ ℂ) ℂ) hb
        rw [hval_true, hval_false] at hC
        exact hq_ne ((algebraMap ℚ ℂ).injective (by simpa using hC))
      · rfl
    have hli := TauCeti.linearIndependent_exp u u_inj
    let l : Bool →₀ integralClosure ℚ ℂ :=
      Finsupp.single false (-((S : integralClosure ℚ ℂ) ^ 2)) + Finsupp.single true 1
    have hu_false : Complex.exp ((u false : integralClosure ℚ ℂ) : ℂ) = 1 := by
      simp [u]
    have hu_true : Complex.exp ((u true : integralClosure ℚ ℂ) : ℂ) =
        ((Real.exp ((h : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by
      have harg : ((u true : integralClosure ℚ ℂ) : ℂ) = (((h : ℝ) / (p : ℝ) : ℝ) : ℂ) := by
        change algebraMap (integralClosure ℚ ℂ) ℂ (u true) = _
        rw [hval_true]
        simp [q]
      rw [harg, ← Complex.ofReal_exp]
    have hsum0 : (l.sum fun b c ↦ c • Complex.exp ((u b : integralClosure ℚ ℂ) : ℂ)) = 0 := by
      rw [Finsupp.sum_fintype l
        (fun b c ↦ c • Complex.exp ((u b : integralClosure ℚ ℂ) : ℂ))
        (fun _ ↦ zero_smul _ _), Fintype.sum_bool]
      simp only [l, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : false ≠ true),
        Finsupp.single_eq_of_ne (by decide : true ≠ false),
        zero_add, add_zero, one_smul, hu_false, hu_true]
      rw [Algebra.smul_def, mul_one, map_neg, map_pow, map_natCast, ← heq]
      push_cast
      ring
    have hl_zero := (linearIndependent_iff.mp hli) l hsum0
    have hl_true : l true = 0 := congrArg (fun f : Bool →₀ integralClosure ℚ ℂ ↦ f true) hl_zero
    simp [l] at hl_true

private lemma restrict_nsRefutation_filter_deg {p d : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))}
    {E_set R_ax : Finset (MvPolynomial (σ ⊕ τ) (ZMod p))}
    (L : let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
      NSRefutation (F.image (MvPolynomial.rename Sum.inl) ∪ E_set ∪ R_ax))
    (hdeg : L.degree ≤ d) :
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    let F_le : Finset (MvPolynomial σ (ZMod p)) := F.filter fun f ↦ f.totalDegree ≤ d
    ∃ L_le : NSRefutation (F_le.image (MvPolynomial.rename Sum.inl) ∪ E_set ∪ R_ax),
      L_le.degree ≤ d := by
  intro _ F_le
  dsimp only at L
  let S_orig := F.image (MvPolynomial.rename Sum.inl) ∪ E_set ∪ R_ax
  let S_le := F_le.image (MvPolynomial.rename Sum.inl) ∪ E_set ∪ R_ax
  have hsub : S_le ⊆ S_orig :=
    Finset.union_subset_union_left (Finset.union_subset_union_left
      (Finset.image_subset_image (Finset.filter_subset _ _)))
  have hzero_diff : ∀ q ∈ S_orig \ S_le, L.coeff q = 0 := by
    intro q hq
    obtain ⟨hq_orig, hq_not_le⟩ := Finset.mem_sdiff.mp hq
    have hqF : q ∈ F.image (MvPolynomial.rename Sum.inl) := by
      rcases Finset.mem_union.mp hq_orig with hFE | hR
      · rcases Finset.mem_union.mp hFE with hF | hE
        · exact hF
        · exact False.elim (hq_not_le (Finset.mem_union_left _ (Finset.mem_union_right _ hE)))
      · exact False.elim (hq_not_le (Finset.mem_union_right _ hR))
    obtain ⟨f, hfF, rfl⟩ := Finset.mem_image.mp hqF
    have hf_gt : d < f.totalDegree := by
      by_contra hle
      exact hq_not_le (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hfF, Nat.le_of_not_lt hle⟩, rfl⟩)))
    have hq_deg : f.totalDegree ≤ (MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ) f :
        MvPolynomial (σ ⊕ τ) (ZMod p)).totalDegree := by
      simpa [evalRight_rename_inl] using
        totalDegree_evalRight_le (fun _ : τ ↦ (0 : ZMod p))
          (MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ) f)
    have hq_nz : (MvPolynomial.rename Sum.inl f : MvPolynomial (σ ⊕ τ) (ZMod p)) ≠ 0 := by
      intro h0
      have hf0 := congrArg (evalRight (fun _ : τ ↦ (0 : ZMod p))) h0
      rw [evalRight_rename_inl, map_zero] at hf0
      rw [hf0, MvPolynomial.totalDegree_zero] at hf_gt
      omega
    by_contra hc_nz
    have hmul := L.totalDegree_coeff_mul_le hq_orig
    rw [MvPolynomial.totalDegree_mul_of_isDomain hc_nz hq_nz] at hmul
    have := hmul.trans hdeg
    omega
  refine ⟨{
    coeff := L.coeff
    sum_eq_one := by
      rw [Finset.sum_subset hsub (fun q hq_orig hq_not ↦ by
        rw [hzero_diff q (Finset.mem_sdiff.mpr ⟨hq_orig, hq_not⟩), zero_mul])]
      exact L.sum_eq_one
  }, ?_⟩
  rw [NSRefutation.degree_le_iff]
  intro q hq
  exact (L.totalDegree_coeff_mul_le (hsub hq)).trans hdeg

private lemma false_of_isUnsolvable_filter_deg_le_and_pseudo_one {p d e : ℕ} [Fact p.Prime]
    {σ : Type*} {F : Finset (MvPolynomial σ (ZMod p))}
    (hUnsat : IsUnsolvable (F.filter fun f ↦ f.totalDegree ≤ d))
    {Ω : Finset (Design (ZMod p) F d)}
    (hps : IsPseudoSolution F d e 1 Ω) : False := by
  classical
  let F_le := F.filter fun f ↦ f.totalDegree ≤ d
  obtain ⟨ω₀, hω₀_mem⟩ := (isPseudoSolution_iff.mp hps).1
  cases d with
  | zero =>
    have hnot_sol : ¬ IsSolution F_le (fun _ ↦ 0) := fun hsol ↦ hUnsat ⟨fun _ ↦ 0, hsol⟩
    rw [isSolution_iff] at hnot_sol
    push Not at hnot_sol
    obtain ⟨f, hf, hfz⟩ := hnot_sol
    obtain ⟨hfF, hfdeg⟩ := Finset.mem_filter.mp hf
    have hf_eq0 : f.totalDegree = 0 := Nat.eq_zero_of_le_zero hfdeg
    have hf_C : f = MvPolynomial.C (f.coeff 0) :=
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := f)).mp hf_eq0
    have hc_nz : f.coeff 0 ≠ 0 := by
      intro hc0
      apply hfz
      rw [hf_C, hc0, map_zero, map_zero]
    have hmul_deg : (f * MvPolynomial.C (f.coeff 0)⁻¹).totalDegree ≤ 0 := by
      rw [hf_C, ← map_mul, MvPolynomial.totalDegree_C]
    have hmul_eq1 : f * MvPolynomial.C (f.coeff 0)⁻¹ = 1 := by
      nth_rw 1 [hf_C]
      rw [← map_mul, mul_inv_cancel₀ hc_nz, map_one]
    have h0 := ω₀.eval_mul_of_mem hfF (MvPolynomial.C (f.coeff 0)⁻¹) hmul_deg
    rw [hmul_eq1, ω₀.eval_one] at h0
    exact one_ne_zero h0
  | succ d' =>
    let ω₀' : Design (ZMod p) F_le (d' + 1) :=
      { toLinearMap := ω₀.toLinearMap
        map_one' := ω₀.map_one'
        map_mul_mem' := fun f hf g hfg ↦ ω₀.map_mul_mem' f (Finset.mem_filter.mp hf).1 g hfg }
    have hF_le_deg : ∀ f ∈ F_le, f.totalDegree ≤ d' + 1 := fun f hf ↦ (Finset.mem_filter.mp hf).2
    obtain ⟨g₁, g₂, hconf⟩ :=
      Design.exists_isConflictPair_of_isUnsolvable hUnsat (Nat.succ_pos d') hF_le_deg ω₀'
    let T : PolyTree (ZMod p) σ (d' + 1)
        (MvPolynomial σ (ZMod p) × MvPolynomial σ (ZMod p)) := .leaf (g₁, g₂)
    have hT : T.HeightLE e := PolyTree.heightLE_leaf _ (g₁, g₂)
    have hbound := (isPseudoSolution_iff.mp hps).2 T hT
    rw [one_mul] at hbound
    have hsub : (Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T.eval ω.toLinearMap).1
        (T.eval ω.toLinearMap).2) ⊆ Ω := Finset.filter_subset _ _
    have hcard_nat : Ω.card ≤ (Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T.eval ω.toLinearMap).1
        (T.eval ω.toLinearMap).2).card := by
      convert Nat.cast_le (α := ℝ).mp hbound
    have heq : Ω.filter (fun ω ↦ ¬ ω.IsConflictPair (T.eval ω.toLinearMap).1
        (T.eval ω.toLinearMap).2) = Ω :=
      Finset.eq_of_subset_of_card_le hsub hcard_nat
    have hmem_f : ω₀ ∈ Ω.filter (fun ω ↦ ¬ ω.IsConflictPair (T.eval ω.toLinearMap).1
        (T.eval ω.toLinearMap).2) := by
      rw [heq]; exact hω₀_mem
    have hnot_conf := (Finset.mem_filter.mp hmem_f).2
    simp only [T, PolyTree.eval_leaf] at hnot_conf
    exact hnot_conf hconf

end Helpers

section ApplicationsAndErrata

/-- Minimal-accuracy logarithmic bound (Eq. (6)): if $S \ge 2$ and every integer
$1 \le h' < h$ satisfies $e^{h'/p} < S^2$, then $h \le 2 p \lceil \log_2 S \rceil$. -/
theorem minimal_accuracy_le_clog {p : ℕ} [Fact p.Prime] {S h : ℕ} (hS : 2 ≤ S)
    (hmin : ∀ h' : ℕ, 1 ≤ h' → h' < h → Real.exp ((h' : ℝ) / (p : ℝ)) < (S : ℝ) ^ 2) :
    h ≤ 2 * p * Nat.clog 2 S := by
  have hp : p.Prime := Fact.out
  have hclog_pos : 1 ≤ Nat.clog 2 S := Nat.clog_pos (by decide : 1 < 2) hS
  by_cases hh2 : h < 2
  · have h2p_ge : 2 ≤ 2 * p * Nat.clog 2 S := by nlinarith [hp.two_le]
    omega
  · have hh1_pos : 1 ≤ h - 1 := by omega
    have hh1_lt : h - 1 < h := by omega
    have hlt_S := hmin (h - 1) hh1_pos hh1_lt
    have hS_le : (S : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 S := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) S
    have hS2_le : (S : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * Nat.clog 2 S) := by
      have hsq : (S : ℝ) ^ 2 ≤ ((2 : ℝ) ^ Nat.clog 2 S) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg S) hS_le 2
      have hpow_eq : ((2 : ℝ) ^ Nat.clog 2 S) ^ 2 = (2 : ℝ) ^ (2 * Nat.clog 2 S) := by
        rw [← pow_mul, mul_comm (Nat.clog 2 S) 2]
      linarith
    have h2_lt_exp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpow_le_exp :
        (2 : ℝ) ^ (2 * Nat.clog 2 S) ≤ Real.exp ((2 * Nat.clog 2 S : ℕ) : ℝ) := by
      calc (2 : ℝ) ^ (2 * Nat.clog 2 S)
          ≤ (Real.exp 1) ^ (2 * Nat.clog 2 S) :=
            pow_le_pow_left₀ (by norm_num) h2_lt_exp1.le _
        _ = Real.exp (((2 * Nat.clog 2 S : ℕ) : ℝ) * 1) :=
            (Real.exp_nat_mul 1 _).symm
        _ = Real.exp ((2 * Nat.clog 2 S : ℕ) : ℝ) := by rw [mul_one]
    have hexp_lt :
        Real.exp (((h - 1 : ℕ) : ℝ) / (p : ℝ)) < Real.exp ((2 * Nat.clog 2 S : ℕ) : ℝ) :=
      (hlt_S.trans_le hS2_le).trans_le hpow_le_exp
    have hdiv_lt : ((h - 1 : ℕ) : ℝ) / (p : ℝ) < ((2 * Nat.clog 2 S : ℕ) : ℝ) :=
      Real.exp_lt_exp.mp hexp_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hmul_lt : ((h - 1 : ℕ) : ℝ) < ((2 * Nat.clog 2 S) * p : ℕ) := by
      rw [Nat.cast_mul]
      exact (div_lt_iff₀ hp_pos).mp hdiv_lt
    have hnat_lt : h - 1 < (2 * Nat.clog 2 S) * p := Nat.cast_lt.mp hmul_lt
    have hrw : (2 * Nat.clog 2 S) * p = 2 * p * Nat.clog 2 S := by ring
    omega

/-- Second part of Theorem 3.2 for `ENS`: if $h \ge 1$ is minimal satisfying
$S^2 \le e^{h/p}$ and $(2 p + 1) \lceil \log_2 S \rceil \le e$, then $\mathcal{F}$ has no
$(d, e, S^{-1})$-pseudo-solution over $\mathbb{F}_p$. -/
theorem no_pseudoSolution_of_ens_minimal_h {p d e : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : ENSRefutation p τ F)
    (hdeg : pf.degree ≤ d)
    (hacc : (pf.extCard : ℝ) ^ 2 ≤ Real.exp ((pf.accuracy : ℝ) / (p : ℝ)))
    (hmin : ∀ h' : ℕ, 1 ≤ h' → h' < pf.accuracy →
      Real.exp ((h' : ℝ) / (p : ℝ)) < (pf.extCard : ℝ) ^ 2)
    (he : (2 * p + 1) * Nat.clog 2 pf.extCard ≤ e)
    {Ω : Finset (Design (ZMod p) F d)}
    (hps : IsPseudoSolution F d e ((pf.extCard : ℝ)⁻¹) Ω) :
    False := by
  by_cases hS0 : pf.extCard = 0
  · have hE0 : levelsPolys pf.levels = ∅ := Finset.card_eq_zero.mp hS0
    obtain ⟨ω, _⟩ := (isPseudoSolution_iff.mp hps).1
    exact false_of_nsRefutation_empty_ext' hE0 pf.refutation hdeg ω
  · by_cases hS1 : pf.extCard = 1
    · obtain ⟨L_le, _⟩ := restrict_nsRefutation_filter_deg pf.refutation hdeg
      let pf_le : ENSRefutation p τ (F.filter fun f ↦ f.totalDegree ≤ d) :=
        { accuracy := pf.accuracy
          one_le_accuracy := pf.one_le_accuracy
          levels := pf.levels
          one_le_levels := pf.one_le_levels
          stratified := pf.stratified
          refutation := L_le }
      have hUnsat := pf_le.isUnsolvable
      have hps1 : IsPseudoSolution F d e 1 Ω := by
        simpa [hS1] using hps
      exact false_of_isUnsolvable_filter_deg_le_and_pseudo_one hUnsat hps1
    · have hS2 : 2 ≤ pf.extCard := by omega
      have hh_le : pf.accuracy ≤ 2 * p * Nat.clog 2 pf.extCard :=
        minimal_accuracy_le_clog hS2 hmin
      have he' : pf.accuracy + Nat.clog 2 pf.extCard ≤ e := by
        have hrw : (2 * p + 1) * Nat.clog 2 pf.extCard =
            2 * p * Nat.clog 2 pf.extCard + Nat.clog 2 pf.extCard := by ring
        omega
      have hstrict : (pf.extCard : ℝ) ^ 2 < Real.exp ((pf.accuracy : ℝ) / (p : ℝ)) :=
        sq_lt_exp_of_sq_le_exp pf.one_le_accuracy (by omega) hacc
      have hS_posR : (0 : ℝ) < (pf.extCard : ℝ) := by positivity
      have hexp_pos : 0 < Real.exp ((pf.accuracy : ℝ) / (p : ℝ)) := Real.exp_pos _
      have hγ :
          (pf.extCard : ℝ) * Real.exp (-((pf.accuracy : ℝ) / (p : ℝ))) < (pf.extCard : ℝ)⁻¹ := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hexp_pos, inv_mul_eq_div,
          lt_div_iff₀ hS_posR]
        simpa [sq] using hstrict
      exact no_pseudoSolution_of_ens pf hdeg he' hγ hps

/-- Second part of Theorem 3.2 for `UENS`: if $h \ge 1$ is minimal satisfying
$S^2 \le e^{h/p}$ and $(2 p + 1) \lceil \log_2 S \rceil \le e$, then $\mathcal{F}$ has no
$(d, e, S^{-1})$-pseudo-solution over $\mathbb{F}_p$. -/
theorem no_pseudoSolution_of_uens_minimal_h {p d e : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : UENSRefutation p τ F)
    (hdeg : pf.degree ≤ d)
    (hacc : (pf.extCard : ℝ) ^ 2 ≤ Real.exp ((pf.accuracy : ℝ) / (p : ℝ)))
    (hmin : ∀ h' : ℕ, 1 ≤ h' → h' < pf.accuracy →
      Real.exp ((h' : ℝ) / (p : ℝ)) < (pf.extCard : ℝ) ^ 2)
    (he : (2 * p + 1) * Nat.clog 2 pf.extCard ≤ e)
    {Ω : Finset (Design (ZMod p) F d)}
    (hps : IsPseudoSolution F d e ((pf.extCard : ℝ)⁻¹) Ω) :
    False := by
  by_cases hS0 : pf.extCard = 0
  · let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    have hcard0 : (pf.extPolys.map UnstructuredExtPoly.poly).toFinset.card = 0 := hS0
    have hE0 : (pf.extPolys.map UnstructuredExtPoly.poly).toFinset = ∅ :=
      Finset.card_eq_zero.mp hcard0
    obtain ⟨ω, _⟩ := (isPseudoSolution_iff.mp hps).1
    exact false_of_nsRefutation_empty_ext' hE0 pf.refutation hdeg ω
  · by_cases hS1 : pf.extCard = 1
    · obtain ⟨L_le, _⟩ := restrict_nsRefutation_filter_deg pf.refutation hdeg
      let pf_le : UENSRefutation p τ (F.filter fun f ↦ f.totalDegree ≤ d) :=
        { accuracy := pf.accuracy
          one_le_accuracy := pf.one_le_accuracy
          extPolys := pf.extPolys
          extVars := pf.extVars
          extVars_superset := pf.extVars_superset
          card_lt_exp := pf.card_lt_exp
          refutation := L_le }
      have hUnsat := pf_le.isUnsolvable
      have hps1 : IsPseudoSolution F d e 1 Ω := by
        simpa [hS1] using hps
      exact false_of_isUnsolvable_filter_deg_le_and_pseudo_one hUnsat hps1
    · have hS2 : 2 ≤ pf.extCard := by omega
      have hh_le : pf.accuracy ≤ 2 * p * Nat.clog 2 pf.extCard :=
        minimal_accuracy_le_clog hS2 hmin
      have he' : pf.accuracy + Nat.clog 2 pf.extCard ≤ e := by
        have hrw : (2 * p + 1) * Nat.clog 2 pf.extCard =
            2 * p * Nat.clog 2 pf.extCard + Nat.clog 2 pf.extCard := by ring
        omega
      have hstrict : (pf.extCard : ℝ) ^ 2 < Real.exp ((pf.accuracy : ℝ) / (p : ℝ)) :=
        sq_lt_exp_of_sq_le_exp pf.one_le_accuracy (by omega) hacc
      have hS_posR : (0 : ℝ) < (pf.extCard : ℝ) := by positivity
      have hexp_pos : 0 < Real.exp ((pf.accuracy : ℝ) / (p : ℝ)) := Real.exp_pos _
      have hγ :
          (pf.extCard : ℝ) * Real.exp (-((pf.accuracy : ℝ) / (p : ℝ))) < (pf.extCard : ℝ)⁻¹ := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hexp_pos, inv_mul_eq_div,
          lt_div_iff₀ hS_posR]
        simpa [sq] using hstrict
      exact no_pseudoSolution_of_uens pf hdeg he' hγ hps

/-- Open Problem 3.5 (Section 3, `main.tex:205, 625–630`): construct unsolvable polynomial
families $\mathcal{F}_n$ over $\mathbb{F}_p$ with $N_n \ge 1$ variables containing all Boolean
axioms $x^2 - x$ and obeying the polynomial growth bounds (Eq. (2)) for some constant $c \ge 1$
and all $n \ge 2$ (noting that at $n = 1$, $1^c = 1$ with $N_1 \ge 1$ and Boolean axioms would
force $\mathcal{F}_1 = \{x_0^2 - x_0\}$, which is solvable), such that for every real $r \ge 1$
and all sufficiently large $n \ge n_0 \ge 2$, $\mathcal{F}_n$ admits a
$(\lceil (\log_2 n)^r \rceil, \lceil r \log_2 n \rceil, n^{-r})$-pseudo-solution. -/
@[nolint defsWithUnderscore]
def Problem_15_1_23d (p : ℕ) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧
    ∃ (N : ℕ → ℕ) (F : ∀ n : ℕ, Finset (MvPolynomial (Fin (N n)) (ZMod p))),
      (∀ n : ℕ, 2 ≤ n → 1 ≤ N n ∧ IsUnsolvable (F n) ∧ HasBooleanAxioms (F n) ∧
        (F n).card ≤ n ^ c ∧ N n ≤ n ^ c ∧ ∀ f ∈ F n, f.totalDegree ≤ c) ∧
      ∀ r : ℝ, 1 ≤ r → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        ∃ Ω : Finset (Design (ZMod p) (F n) ⌈(Real.logb 2 (n : ℝ)) ^ r⌉₊),
          IsPseudoSolution (F n) ⌈(Real.logb 2 (n : ℝ)) ^ r⌉₊ ⌈r * Real.logb 2 (n : ℝ)⌉₊
            ((n : ℝ) ^ (-r)) Ω

/-- Unfolding characterization of `Problem_15_1_23d`. -/
theorem problem_15_1_23d_def (p : ℕ) :
    Problem_15_1_23d p ↔
      ∃ c : ℕ, 1 ≤ c ∧
        ∃ (N : ℕ → ℕ) (F : ∀ n : ℕ, Finset (MvPolynomial (Fin (N n)) (ZMod p))),
          (∀ n : ℕ, 2 ≤ n → 1 ≤ N n ∧ IsUnsolvable (F n) ∧ HasBooleanAxioms (F n) ∧
            (F n).card ≤ n ^ c ∧ N n ≤ n ^ c ∧ ∀ f ∈ F n, f.totalDegree ≤ c) ∧
          ∀ r : ℝ, 1 ≤ r → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
            ∃ Ω : Finset (Design (ZMod p) (F n) ⌈(Real.logb 2 (n : ℝ)) ^ r⌉₊),
              IsPseudoSolution (F n) ⌈(Real.logb 2 (n : ℝ)) ^ r⌉₊ ⌈r * Real.logb 2 (n : ℝ)⌉₊
                ((n : ℝ) ^ (-r)) Ω :=
  Iff.rfl

/-- Base-2 logarithm convention sanity check for Theorem 3.2: Section 1 of `arXiv:2301.10617v3`
explicitly declares that all logarithms are base $2$, so `Nat.clog 2 S` directly matches the
paper. For $S = 16$, the natural-logarithm ceiling $\lceil \ln 16 \rceil = 3$ is strictly smaller
than the binary-logarithm ceiling $\lceil \log_2 16 \rceil = 4$, and no decision tree
$T : \mathrm{PolyTree}\;(\mathbb{Z}/2\mathbb{Z})\;(\mathrm{Fin}\,16)\;1\;(\mathrm{Fin}\,16)$
of height $\le \lceil \ln 16 \rceil$ can isolate a non-vanishing summand $X_{T(\omega)}$ for every
degree-$1$ Boolean design $\omega$ satisfying $\omega(\sum_{j < 16} X_j) = 1$. -/
theorem errata_2_natural_log_insufficient :
    ⌈Real.log 16⌉₊ = 3 ∧
    Nat.clog 2 16 = 4 ∧
    (2 : ℕ) ^ ⌈Real.log 16⌉₊ < 16 ∧
    16 ≤ (2 : ℕ) ^ Nat.clog 2 16 ∧
    ¬ ∃ T : PolyTree (ZMod 2) (Fin 16) 1 (Fin 16),
      T.HeightLE ⌈Real.log 16⌉₊ ∧
      ∀ ω : Design (ZMod 2) (Finset.univ.image booleanAxiom) 1,
        ω.eval (∑ j : Fin 16, MvPolynomial.X j) = 1 →
          ω.eval (MvPolynomial.X (T.eval ω.toLinearMap)) ≠ 0 := by
  have hexp_half : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have hexp_pos_half : Real.exp (1 / 2) < 2 := by
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) < 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2) < Real.exp (-1 / 2) * Real.exp (1 / 2) :=
            mul_lt_mul_of_pos_right hexp_half (Real.exp_pos _)
        _ = Real.exp (-1 / 2 + 1 / 2) := (Real.exp_add _ _).symm
        _ = 1 := by norm_num
    linarith
  have hexp2_lt : Real.exp 2 < 16 := by
    have hpow4 : Real.exp (1 / 2) ^ 4 < (2 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hexp_pos_half (Real.exp_nonneg _) (by decide)
    have hrew : Real.exp (1 / 2) ^ 4 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hexp1_ge : (65 / 24 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hexp3_gt : (16 : ℝ) < Real.exp 3 := by
    have hpow3 : (65 / 24 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hexp1_ge 3
    have hrew : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog_gt2 : (2 : ℝ) < Real.log 16 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2_lt
  have hlog_le3 : Real.log 16 ≤ 3 := (Real.log_le_iff_le_exp (by norm_num)).mpr hexp3_gt.le
  have hceil : ⌈Real.log 16⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by decide)]
    exact ⟨by norm_num; exact hlog_gt2, by norm_num; exact hlog_le3⟩
  have hclog : Nat.clog 2 16 = 4 := by decide
  refine ⟨hceil, hclog, by rw [hceil]; decide, by rw [hclog]; decide, ?_⟩
  rintro ⟨T, hT, hspec⟩
  rw [hceil] at hT
  obtain ⟨S, hScard, hSmem⟩ := polyTree_exists_finset_eval_mem hT
  have hcard_le8 : S.card ≤ 8 := hScard.trans_eq (by rw [ZMod.card]; decide)
  have huniv_sub : (Finset.univ : Finset (Fin 16)) ⊆ S := by
    intro i _
    let a : Fin 16 → ZMod 2 := fun j ↦ if j = i then 1 else 0
    have ha : IsSolution (Finset.univ.image booleanAxiom) a := by
      intro f hf
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
      rw [eval_booleanAxiom]
      dsimp only [a]
      by_cases hj : j = i <;> simp [hj]
    let ω : Design (ZMod 2) (Finset.univ.image booleanAxiom) 1 := Design.ofSolution 1 ha
    have hX_deg : ∀ j : Fin 16,
        (MvPolynomial.X j : MvPolynomial (Fin 16) (ZMod 2)).totalDegree ≤ 1 := fun j ↦ by
      rw [MvPolynomial.X]
      simp
    have hsum_deg :
        (∑ j : Fin 16, (MvPolynomial.X j : MvPolynomial (Fin 16) (ZMod 2))).totalDegree ≤ 1 :=
      MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ hX_deg j
    have hsum1 : ω.eval (∑ j : Fin 16, MvPolynomial.X j) = 1 := by
      rw [Design.ofSolution_eval_of_le ha hsum_deg, map_sum]
      simp [a]
    have hne := hspec ω hsum1
    rw [Design.ofSolution_eval_of_le ha (hX_deg (T.eval ω.toLinearMap)),
      MvPolynomial.eval_X] at hne
    have heq : T.eval ω.toLinearMap = i := by
      by_contra hji
      exact hne (by simp [a, hji])
    rw [← heq]
    exact hSmem ω.toLinearMap
  have h16_le : 16 ≤ S.card := by
    simpa using Finset.card_le_card huniv_sub
  omega

end ApplicationsAndErrata

end Papers.arxiv_2301_10617
