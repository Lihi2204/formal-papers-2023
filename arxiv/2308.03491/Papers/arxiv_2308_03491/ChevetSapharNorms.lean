module
/-
Source paper attribution (adapted work):
Authors: M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado.
Title: "p-Summing Bloch mappings on the complex unit disc", arXiv:2308.03491 (v2),
https://arxiv.org/abs/2308.03491. Copyright © 2023 the authors; licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Adapted: AI-generated Lean 4 formalization; no author endorsement implied.
-/

public import Papers.arxiv_2308_03491.BlochMolecules

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# $p$-Chevet–Saphar Bloch Norms and Reasonable Crossnorms

Formalizes Section 2.3 (`\subsection{$p$-Chevet--Saphar Bloch norms}`, lines 771–951) of
`arXiv:2308.03491v2` under standard Lean axioms:

1. **The $p$-Chevet–Saphar Bloch norm (`Definition 2.5`, lines 777–793)**:
   `lpFinNorm`, `chevetSapharBlochNorm` ($d_p^{\widehat{\mathcal{B}}}(\gamma)$ on
   $\mathrm{lin}(\Gamma(\mathbb{D})) \otimes X$ for $1 \le p \le \infty$), and
   `IsBlochReasonableCrossnorm`.
2. **Norm and reasonable crossnorm properties (`Theorem 2.6`,
   lines 795–897)**: absolute homogeneity `chevetSapharBlochNorm_smul`, triangle inequality
   `chevetSapharBlochNorm_add_le`, finite Hölder pairing bound
   `norm_eval_smulVec_le_chevetSapharBlochNorm`, positive definiteness
   `eq_zero_of_chevetSapharBlochNorm_eq_zero`, reasonable crossnorm witness
   `isBlochReasonableCrossnorm_chevetSapharBlochNorm`, and the normed space
   `ChevetSapharMoleculeSpace p X` ($\mathrm{lin}(\Gamma(\mathbb{D}))
   \otimes_{d_p^{\widehat{\mathcal{B}}}} X$).
3. **End-point identifications (`Proposition 2.7`, lines 901–951)**:
   `chevetSapharBlochNorm_one_eq_atomicProjectiveNorm` ($d_1^{\widehat{\mathcal{B}}}(\gamma) =
   \pi(\gamma)$) and `chevetSapharBlochNorm_top_eq` ($d_\infty^{\widehat{\mathcal{B}}}(\gamma)$).

## Main declarations

* `lpFinNorm`, `chevetSapharBlochNorm`, `chevetSapharBlochNorm_smul`,
  `chevetSapharBlochNorm_add_le`, `norm_eval_smulVec_le_chevetSapharBlochNorm`,
  `eq_zero_of_chevetSapharBlochNorm_eq_zero`.
* `IsBlochReasonableCrossnorm`, `isBlochReasonableCrossnorm_chevetSapharBlochNorm`,
  `ChevetSapharMoleculeSpace`.
* `chevetSapharBlochNorm_one_eq_atomicProjectiveNorm`, `chevetSapharBlochNorm_top_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03491v2`) Section 2.3
(lines 771–951): Definition 2.5 (lines 777–793), Theorem 2.6 (`\label{teo-che-norms}`,
lines 795–897), and Proposition 2.7 (`\label{1-nuclear-proj}`, lines 901–951). Note that in `v2`
(lines 888–896), the proof of Theorem 2.6 bounds `|(g ⊗ x*)(γ)|` directly in terms of
$d_p^{\widehat{\mathcal{B}}}(\gamma)$ without invoking Proposition 2.4.
-/

public section

namespace Papers.arxiv_2308_03491

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Real

/-! ### 1. Finite $\ell_p$ Norms and the $p$-Chevet–Saphar Bloch Norm (`Definition 2.5`) -/

section ChevetSaphar

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma one_sub_sq_pos_cs {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma eq_zero_of_forall_dual_eq_zero_cs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (v : E) (h : ∀ g : StrongDual ℂ E, g v = 0) : v = 0 := by
  by_contra hv
  obtain ⟨g, _, hgv⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
  rw [h g] at hgv
  exact hv (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hgv.symm))

private lemma sum_filter_smul_eq_of_forall_smulVec_eq_zero_cs {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X)
    (hpair : ∀ (g : NormBlochSpace ℂ) (xStar : StrongDual ℂ X),
      (∑ i : Fin n, lam i • blochAtomTensor (z i).2 (x i))
        (NormBlochSpace.smulVec g xStar) = 0)
    (w : ball (0 : ℂ) 1) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ z i = w), lam i • x i) = 0 := by
  classical
  refine eq_zero_of_forall_dual_eq_zero_cs _ fun xStar ↦ ?_
  let m : ball (0 : ℂ) 1 →₀ ℂ := ∑ i : Fin n, Finsupp.single (z i) (lam i * xStar (x i))
  have hm_zero : Finsupp.linearCombination ℂ (fun u : ball (0 : ℂ) 1 ↦ blochAtom u.2) m = 0 := by
    refine BlochFreeSpace.ext (ContinuousLinearMap.ext fun g ↦ ?_)
    rw [BlochFreeSpace.coe_zero, zero_apply, ← BlochFreeSpace.subtypeLM_apply]
    have hmap : BlochFreeSpace.subtypeLM
        (Finsupp.linearCombination ℂ (fun u : ball (0 : ℂ) 1 ↦ blochAtom u.2) m) g =
        (∑ i : Fin n, lam i • blochAtomTensor (z i).2 (x i))
          (NormBlochSpace.smulVec g xStar) := by
      dsimp only [m]
      rw [map_sum, map_sum, sum_apply, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.linearCombination_single, map_smul, BlochFreeSpace.subtypeLM_apply,
        coe_blochAtom, smul_apply, NormBlochSpace.derivEvalCLM_apply,
        smul_apply, blochAtomTensor_apply_smulVec, smul_eq_mul, smul_eq_mul]
      ring
    rw [hmap, hpair g xStar]
  have hm_eq : m = 0 :=
    (linearIndependent_iff_injective_finsuppLinearCombination.mp linearIndependent_blochAtom)
      (hm_zero.trans (map_zero _).symm)
  have hmw : m w = 0 := by rw [hm_eq, Finsupp.coe_zero, Pi.zero_apply]
  have heval_m : m w = ∑ i ∈ Finset.univ.filter (fun i ↦ z i = w), lam i * xStar (x i) := by
    dsimp only [m]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, Finset.filter_insert, ih]
      split_ifs with haw
      · rw [Finset.sum_insert (by simp [ha])]
      · rw [zero_add]
  rw [heval_m] at hmw
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hmw
  rw [map_smul, smul_eq_mul]

private lemma atomicProjectiveNorm_set_nonempty_cs (γ : VectorBlochMoleculeSpace X) :
    {r : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X),
      IsMoleculeRep γ lam z x ∧
        r = ∑ i : Fin n, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖}.Nonempty := by
  obtain ⟨n, lam, z, x, hrep⟩ := exists_fin_rep_VectorBlochMoleculeSpace γ
  exact ⟨_, ⟨n, lam, z, x, hrep, rfl⟩⟩

/-- Finite $\ell_p$-norm of the vector norms `(‖x i‖)_{i : Fin n}` for $1 \le p \le \infty$. -/
noncomputable def lpFinNorm (p : ℝ≥0∞) {n : ℕ} (x : Fin n → X) : ℝ :=
  if p = ∞ then ⨆ i : Fin n, ‖x i‖
  else (∑ i : Fin n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal)

omit [NormedSpace ℂ X] in
lemma lpFinNorm_def (p : ℝ≥0∞) {n : ℕ} (x : Fin n → X) :
    lpFinNorm p x = if p = ∞ then ⨆ i : Fin n, ‖x i‖
      else (∑ i : Fin n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) := by
  dsimp [lpFinNorm]

omit [NormedSpace ℂ X] in
@[simp] lemma lpFinNorm_top {n : ℕ} (x : Fin n → X) :
    lpFinNorm ∞ x = ⨆ i : Fin n, ‖x i‖ := by rw [lpFinNorm_def]; simp

omit [NormedSpace ℂ X] in
@[simp] lemma lpFinNorm_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ∞) {n : ℕ} (x : Fin n → X) :
    lpFinNorm p x = (∑ i : Fin n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [lpFinNorm_def]; simp [hp]

omit [NormedSpace ℂ X] in
lemma lpFinNorm_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (x : Fin n → X) :
    0 ≤ lpFinNorm p x := by
  by_cases hp : p = ∞
  · subst hp; rw [lpFinNorm_top]
    cases isEmpty_or_nonempty (Fin n)
    · simp
    · exact le_ciSup_of_le (Set.toFinite _).bddAbove (Classical.arbitrary _) (norm_nonneg _)
  · rw [lpFinNorm_of_ne_top hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

omit [NormedSpace ℂ X] in
@[simp] lemma lpFinNorm_zero_fin (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Fin 0 → X) :
    lpFinNorm p x = 0 := by
  by_cases hp : p = ∞
  · subst hp; rw [lpFinNorm_top]; simp
  · rw [lpFinNorm_of_ne_top hp]
    have hr0 : 0 < p.toReal :=
      zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p))
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Real.zero_rpow (one_div_ne_zero hr0.ne')

omit [NormedSpace ℂ X] in
@[simp] lemma lpFinNorm_single (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : X) :
    lpFinNorm p (fun _ : Fin 1 ↦ x) = ‖x‖ := by
  by_cases hp : p = ∞
  · subst hp; rw [lpFinNorm_top]; exact ciSup_unique
  · rw [lpFinNorm_of_ne_top hp]
    have hr0 : 0 < p.toReal :=
      zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p))
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_div]
    exact Real.rpow_rpow_inv (norm_nonneg x) hr0.ne'

omit [NormedSpace ℂ X] in
/-- Discrete Hölder pairing bound between scalar Bloch derivatives in $\ell_{p^*}$ and vector
norms in $\ell_p$. -/
lemma holder_pSummingLHS_mul_lpFinNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (g : ℂ → ℂ) (x : Fin n → X) :
    (∑ i : Fin n, (‖lam i‖ * ‖deriv g (z i)‖) * ‖x i‖) ≤
      pSummingLHS (conjExponent p) lam z g * lpFinNorm p x := by
  by_cases hp1 : p = 1
  · subst hp1
    rw [conjExponent_one, pSummingLHS_top, lpFinNorm_of_ne_top ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero]
    cases isEmpty_or_nonempty (Fin n)
    · simp
    · calc
        ∑ i : Fin n, (‖lam i‖ * ‖deriv g (z i)‖) * ‖x i‖
            ≤ ∑ i : Fin n, (⨆ j : Fin n, ‖lam j‖ * ‖deriv g (z j)‖) * ‖x i‖ :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
                (le_ciSup (f := fun j : Fin n ↦ ‖lam j‖ * ‖deriv g (z j)‖)
                  (Set.toFinite _).bddAbove i) (norm_nonneg _)
        _ = (⨆ j : Fin n, ‖lam j‖ * ‖deriv g (z j)‖) * ∑ i : Fin n, ‖x i‖ :=
              (Finset.mul_sum _ _ _).symm
  by_cases hptop : p = ∞
  · subst hptop
    rw [conjExponent_top, pSummingLHS_of_ne_top ENNReal.one_ne_top, lpFinNorm_top]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero]
    cases isEmpty_or_nonempty (Fin n)
    · simp
    · calc
        ∑ i : Fin n, (‖lam i‖ * ‖deriv g (z i)‖) * ‖x i‖
            ≤ ∑ i : Fin n, (‖lam i‖ * ‖deriv g (z i)‖) * (⨆ j : Fin n, ‖x j‖) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                (le_ciSup (f := fun j : Fin n ↦ ‖x j‖) (Set.toFinite _).bddAbove i)
                (by positivity)
        _ = (∑ i : Fin n, ‖lam i‖ * ‖deriv g (z i)‖) * (⨆ j : Fin n, ‖x j‖) :=
              (Finset.sum_mul _ _ _).symm
  have hconj := toReal_conjExponent_holderConjugate (p := p) hp1 hptop
  have hqtop : conjExponent p ≠ ∞ := by
    intro htop; have h0 := hconj.symm.pos; rw [htop, ENNReal.toReal_top] at h0; exact lt_irrefl 0 h0
  rw [pSummingLHS_of_ne_top hqtop, lpFinNorm_of_ne_top hptop]
  have h1 : ∀ i : Fin n, |‖lam i‖ * ‖deriv g (z i)‖| = ‖lam i‖ * ‖deriv g (z i)‖ :=
    fun _ ↦ abs_of_nonneg (by positivity)
  have h2 : ∀ i : Fin n, |‖x i‖| = ‖x i‖ := fun _ ↦ abs_of_nonneg (norm_nonneg _)
  simpa only [h1, h2] using Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin n))
    (fun i ↦ ‖lam i‖ * ‖deriv g (z i)‖) (fun i ↦ ‖x i‖) hconj.symm

/-- The $p$-Chevet–Saphar Bloch norm $d_p^{\widehat{\mathcal{B}}}(\gamma)$ on
`VectorBlochMoleculeSpace X` for $1 \le p \le \infty$ (`main.tex` lines 777–783). -/
noncomputable def chevetSapharBlochNorm (p : ℝ≥0∞)
    (γ : VectorBlochMoleculeSpace X) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X),
    IsMoleculeRep γ lam z x ∧ r = pSummingRHS (conjExponent p) lam z * lpFinNorm p x}

lemma chevetSapharBlochNorm_def (p : ℝ≥0∞) (γ : VectorBlochMoleculeSpace X) :
    chevetSapharBlochNorm p γ =
      sInf {r : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X),
        IsMoleculeRep γ lam z x ∧ r = pSummingRHS (conjExponent p) lam z * lpFinNorm p x} := by
  dsimp [chevetSapharBlochNorm]

/-- Nonemptiness of the infimum set defining `chevetSapharBlochNorm p γ`. -/
lemma chevetSaphar_set_nonempty (p : ℝ≥0∞)
    (γ : VectorBlochMoleculeSpace X) :
    {r : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X),
      IsMoleculeRep γ lam z x ∧
        r = pSummingRHS (conjExponent p) lam z * lpFinNorm p x}.Nonempty := by
  obtain ⟨n, lam, z, x, hrep⟩ := exists_fin_rep_VectorBlochMoleculeSpace γ
  exact ⟨_, ⟨n, lam, z, x, hrep, rfl⟩⟩

/-- Lower boundedness of the infimum set defining `chevetSapharBlochNorm p γ`. -/
lemma chevetSaphar_set_bddBelow (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : VectorBlochMoleculeSpace X) :
    BddBelow {r : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X),
      IsMoleculeRep γ lam z x ∧
        r = pSummingRHS (conjExponent p) lam z * lpFinNorm p x} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, lam, z, x, _, rfl⟩
  exact mul_nonneg (pSummingRHS_nonneg (conjExponent p) lam z) (lpFinNorm_nonneg p x)

/-- Nonnegativity of `chevetSapharBlochNorm p`. -/
lemma chevetSapharBlochNorm_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : VectorBlochMoleculeSpace X) :
    0 ≤ chevetSapharBlochNorm p γ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨n, lam, z, x, _, rfl⟩
  exact mul_nonneg (pSummingRHS_nonneg (conjExponent p) lam z) (lpFinNorm_nonneg p x)

/-- Upper bound on `chevetSapharBlochNorm p γ` from any representation `(n, lam, z, x)`. -/
lemma chevetSapharBlochNorm_le_of_rep (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {γ : VectorBlochMoleculeSpace X} {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X) (hrep : IsMoleculeRep γ lam z x) :
    chevetSapharBlochNorm p γ ≤ pSummingRHS (conjExponent p) lam z * lpFinNorm p x :=
  csInf_le (chevetSaphar_set_bddBelow p γ) ⟨n, lam, z, x, hrep, rfl⟩

@[simp] lemma chevetSapharBlochNorm_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    chevetSapharBlochNorm p (0 : VectorBlochMoleculeSpace X) = 0 :=
  le_antisymm
    ((chevetSapharBlochNorm_le_of_rep p (Fin.elim0 : Fin 0 → ℂ) Fin.elim0 Fin.elim0
      isMoleculeRep_zero).trans_eq (by simp))
    (chevetSapharBlochNorm_nonneg p 0)

/-! ### 2. Norm and Reasonable Crossnorm Properties (`Theorem 2.6`) -/

private lemma pSummingRHS_smul_left (q : ℝ≥0∞) [Fact (1 ≤ q)] (c : ℂ) {n : ℕ}
    (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) :
    pSummingRHS q (fun i ↦ c * lam i) z = ‖c‖ * pSummingRHS q lam z := by
  have hpt (g : closedBall (0 : NormBlochSpace ℂ) 1) :
      pSummingLHS q (fun i ↦ c * lam i) z g.1 = ‖c‖ * pSummingLHS q lam z g.1 := by
    by_cases hq : q = ∞
    · subst hq; rw [pSummingLHS_top, pSummingLHS_top]
      cases isEmpty_or_nonempty (Fin n)
      · simp
      · simp_rw [norm_mul, mul_assoc]
        exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm
    · rw [pSummingLHS_of_ne_top hq, pSummingLHS_of_ne_top hq]
      have hr0 : 0 < q.toReal :=
        zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hq (Fact.out : (1 : ℝ≥0∞) ≤ q))
      have hterm (i : Fin n) :
          (‖c * lam i‖ * ‖deriv g.1 (z i)‖) ^ q.toReal =
            ‖c‖ ^ q.toReal * (‖lam i‖ * ‖deriv g.1 (z i)‖) ^ q.toReal := by
        rw [norm_mul, mul_assoc, Real.mul_rpow (norm_nonneg c) (by positivity)]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hr0.ne', Real.rpow_one]
  rw [pSummingRHS_def, pSummingRHS_def]
  simp_rw [hpt]
  have : Nonempty (closedBall (0 : NormBlochSpace ℂ) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm

/-- Absolute homogeneity $d_p^{\widehat{\mathcal{B}}}(c \gamma) = |c|
d_p^{\widehat{\mathcal{B}}}(\gamma)$ (`main.tex` lines 802–808). -/
theorem chevetSapharBlochNorm_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℂ)
    (γ : VectorBlochMoleculeSpace X) :
    chevetSapharBlochNorm p (c • γ) = ‖c‖ * chevetSapharBlochNorm p γ := by
  by_cases hc : c = 0
  · simp [hc]
  have hle : ∀ (a : ℂ) (μ : VectorBlochMoleculeSpace X),
      chevetSapharBlochNorm p (a • μ) ≤ ‖a‖ * chevetSapharBlochNorm p μ := by
    intro a μ
    by_cases ha : a = 0
    · simp [ha]
    have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [← div_le_iff₀' hapos]
    refine le_csInf (chevetSaphar_set_nonempty p μ) ?_
    rintro _ ⟨n, lam, z, x, hrep, rfl⟩
    rw [div_le_iff₀' hapos]
    have hrep_a : IsMoleculeRep (a • μ) (fun i ↦ a * lam i) z x := by
      rw [isMoleculeRep_iff, Submodule.coe_smul, (isMoleculeRep_iff μ lam z x).mp hrep,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm
    exact (chevetSapharBlochNorm_le_of_rep p (fun i ↦ a * lam i) z x hrep_a).trans_eq
      (by rw [pSummingRHS_smul_left, mul_assoc])
  refine le_antisymm (hle c γ) ?_
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  calc
    ‖c‖ * chevetSapharBlochNorm p γ = ‖c‖ * chevetSapharBlochNorm p (c⁻¹ • (c • γ)) := by
      rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ * (‖c⁻¹‖ * chevetSapharBlochNorm p (c • γ)) :=
      mul_le_mul_of_nonneg_left (hle c⁻¹ (c • γ)) hcpos.le
    _ = chevetSapharBlochNorm p (c • γ) := by
      rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

private lemma pSummingRHS_addCases_le (q : ℝ≥0∞) [Fact (1 ≤ q)] {n m : ℕ}
    (lam₁ : Fin n → ℂ) (z₁ : Fin n → ball (0 : ℂ) 1)
    (lam₂ : Fin m → ℂ) (z₂ : Fin m → ball (0 : ℂ) 1) :
    pSummingRHS q (Fin.addCases lam₁ lam₂) (Fin.addCases z₁ z₂) ≤
      if q = ∞ then max (pSummingRHS q lam₁ z₁) (pSummingRHS q lam₂ z₂)
      else (pSummingRHS q lam₁ z₁ ^ q.toReal +
        pSummingRHS q lam₂ z₂ ^ q.toReal) ^ (1 / q.toReal) := by
  have : Nonempty (closedBall (0 : NormBlochSpace ℂ) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  by_cases hq : q = ∞
  · subst hq; simp only [ite_true]; rw [pSummingRHS_def]
    refine ciSup_le fun g ↦ ?_
    rw [pSummingLHS_top]
    by_cases hnm : n + m = 0
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hnm
      simp only [Nat.add_zero, iSup_of_empty', Real.sSup_empty]
      exact le_max_of_le_left (pSummingRHS_nonneg ∞ lam₁ z₁)
    · have : Nonempty (Fin (n + m)) := ⟨⟨0, Nat.pos_of_ne_zero hnm⟩⟩
      refine ciSup_le fun k ↦ ?_
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [Fin.addCases_left]
        refine le_max_of_le_left ((le_ciSup (f := fun i : Fin n ↦ ‖lam₁ i‖ * ‖deriv g.1 (z₁ i)‖)
          (Set.toFinite _).bddAbove i).trans ?_)
        have h := pSummingLHS_le_pSummingRHS ∞ lam₁ z₁ (mem_closedBall_zero_iff.mp g.2)
        rwa [pSummingLHS_top] at h
      · simp only [Fin.addCases_right]
        refine le_max_of_le_right ((le_ciSup (f := fun j : Fin m ↦ ‖lam₂ j‖ * ‖deriv g.1 (z₂ j)‖)
          (Set.toFinite _).bddAbove j).trans ?_)
        have h := pSummingLHS_le_pSummingRHS ∞ lam₂ z₂ (mem_closedBall_zero_iff.mp g.2)
        rwa [pSummingLHS_top] at h
  · simp only [hq, ite_false]; rw [pSummingRHS_def]
    have hr0 : 0 < q.toReal :=
      zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hq (Fact.out : (1 : ℝ≥0∞) ≤ q))
    refine ciSup_le fun g ↦ ?_
    rw [pSummingLHS_of_ne_top hq, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    have hnn₁ : 0 ≤ ∑ i : Fin n, (‖lam₁ i‖ * ‖deriv g.1 (z₁ i)‖) ^ q.toReal :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hnn₂ : 0 ≤ ∑ j : Fin m, (‖lam₂ j‖ * ‖deriv g.1 (z₂ j)‖) ^ q.toReal :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have h1 : (∑ i : Fin n, (‖lam₁ i‖ * ‖deriv g.1 (z₁ i)‖) ^ q.toReal) ≤
        pSummingRHS q lam₁ z₁ ^ q.toReal := by
      have hg1 := pSummingLHS_le_pSummingRHS q lam₁ z₁ (mem_closedBall_zero_iff.mp g.2)
      rw [pSummingLHS_of_ne_top hq, one_div] at hg1
      calc
        ∑ i : Fin n, (‖lam₁ i‖ * ‖deriv g.1 (z₁ i)‖) ^ q.toReal
            = ((∑ i : Fin n, (‖lam₁ i‖ * ‖deriv g.1 (z₁ i)‖) ^ q.toReal) ^ q.toReal⁻¹) ^
                q.toReal := (Real.rpow_inv_rpow hnn₁ hr0.ne').symm
        _ ≤ pSummingRHS q lam₁ z₁ ^ q.toReal :=
              Real.rpow_le_rpow (Real.rpow_nonneg hnn₁ _) hg1 hr0.le
    have h2 : (∑ j : Fin m, (‖lam₂ j‖ * ‖deriv g.1 (z₂ j)‖) ^ q.toReal) ≤
        pSummingRHS q lam₂ z₂ ^ q.toReal := by
      have hg2 := pSummingLHS_le_pSummingRHS q lam₂ z₂ (mem_closedBall_zero_iff.mp g.2)
      rw [pSummingLHS_of_ne_top hq, one_div] at hg2
      calc
        ∑ j : Fin m, (‖lam₂ j‖ * ‖deriv g.1 (z₂ j)‖) ^ q.toReal
            = ((∑ j : Fin m, (‖lam₂ j‖ * ‖deriv g.1 (z₂ j)‖) ^ q.toReal) ^ q.toReal⁻¹) ^
                q.toReal := (Real.rpow_inv_rpow hnn₂ hr0.ne').symm
        _ ≤ pSummingRHS q lam₂ z₂ ^ q.toReal :=
              Real.rpow_le_rpow (Real.rpow_nonneg hnn₂ _) hg2 hr0.le
    exact Real.rpow_le_rpow (add_nonneg hnn₁ hnn₂) (add_le_add h1 h2)
      (div_nonneg zero_le_one hr0.le)

omit [NormedSpace ℂ X] in
private lemma lpFinNorm_addCases_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n m : ℕ}
    (x₁ : Fin n → X) (x₂ : Fin m → X) :
    lpFinNorm p (Fin.addCases x₁ x₂) ≤
      if p = ∞ then max (lpFinNorm p x₁) (lpFinNorm p x₂)
      else (lpFinNorm p x₁ ^ p.toReal + lpFinNorm p x₂ ^ p.toReal) ^ (1 / p.toReal) := by
  by_cases hp : p = ∞
  · subst hp; simp only [ite_true, lpFinNorm_top]
    by_cases hnm : n + m = 0
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hnm
      simp only [Nat.add_zero, iSup_of_empty', Real.sSup_empty]
      exact le_max_of_le_left le_rfl
    · have : Nonempty (Fin (n + m)) := ⟨⟨0, Nat.pos_of_ne_zero hnm⟩⟩
      refine ciSup_le fun k ↦ ?_
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [Fin.addCases_left]
        exact le_max_of_le_left (le_ciSup (f := fun i : Fin n ↦ ‖x₁ i‖)
          (Set.toFinite _).bddAbove i)
      · simp only [Fin.addCases_right]
        exact le_max_of_le_right (le_ciSup (f := fun j : Fin m ↦ ‖x₂ j‖)
          (Set.toFinite _).bddAbove j)
  · simp only [hp, ite_false, lpFinNorm_of_ne_top hp, Fin.sum_univ_add, Fin.addCases_left,
      Fin.addCases_right, one_div]
    have hr0 : 0 < p.toReal :=
      zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p))
    rw [Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hr0.ne',
      Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hr0.ne']

/-- Triangle inequality $d_p^{\widehat{\mathcal{B}}}(\gamma_1 + \gamma_2) \le
d_p^{\widehat{\mathcal{B}}}(\gamma_1) + d_p^{\widehat{\mathcal{B}}}(\gamma_2)$ for all
$1 \le p \le \infty$ (`Theorem 2.6`, lines 810–862). -/
theorem chevetSapharBlochNorm_add_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ₁ γ₂ : VectorBlochMoleculeSpace X) :
    chevetSapharBlochNorm p (γ₁ + γ₂) ≤
      chevetSapharBlochNorm p γ₁ + chevetSapharBlochNorm p γ₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r₁, ⟨n, lam₁, z₁, x₁, hrep₁, rfl⟩, hr₁⟩ :=
    exists_lt_of_csInf_lt (chevetSaphar_set_nonempty p γ₁)
      (lt_add_of_pos_right _ (by positivity : 0 < ε / 4))
  obtain ⟨r₂, ⟨m, lam₂, z₂, x₂, hrep₂, rfl⟩, hr₂⟩ :=
    exists_lt_of_csInf_lt (chevetSaphar_set_nonempty p γ₂)
      (lt_add_of_pos_right _ (by positivity : 0 < ε / 4))
  let A₁ : ℝ := pSummingRHS (conjExponent p) lam₁ z₁
  let B₁ : ℝ := lpFinNorm p x₁
  let A₂ : ℝ := pSummingRHS (conjExponent p) lam₂ z₂
  let B₂ : ℝ := lpFinNorm p x₂
  have hA₁ : 0 ≤ A₁ := pSummingRHS_nonneg (conjExponent p) lam₁ z₁
  have hB₁ : 0 ≤ B₁ := lpFinNorm_nonneg p x₁
  have hA₂ : 0 ≤ A₂ := pSummingRHS_nonneg (conjExponent p) lam₂ z₂
  have hB₂ : 0 ≤ B₂ := lpFinNorm_nonneg p x₂
  let δ : ℝ := min 1 ((ε / 4) / (A₁ + B₁ + A₂ + B₂ + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_mul : δ * (A₁ + B₁ + A₂ + B₂ + 1) ≤ ε / 4 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 ((ε / 4) / (A₁ + B₁ + A₂ + B₂ + 1)))
      (show 0 ≤ A₁ + B₁ + A₂ + B₂ + 1 by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  let A₁' : ℝ := A₁ + δ
  let B₁' : ℝ := B₁ + δ
  let A₂' : ℝ := A₂ + δ
  let B₂' : ℝ := B₂ + δ
  have hA₁'_pos : 0 < A₁' := by linarith
  have hB₁'_pos : 0 < B₁' := by linarith
  have hA₂'_pos : 0 < A₂' := by linarith
  have hB₂'_pos : 0 < B₂' := by linarith
  have hprod₁ : A₁' * B₁' ≤ A₁ * B₁ + ε / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hδ_le1 hδ_pos.le]
  have hprod₂ : A₂' * B₂' ≤ A₂ * B₂ + ε / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hδ_le1 hδ_pos.le]
  suffices hmain : chevetSapharBlochNorm p (γ₁ + γ₂) ≤ A₁' * B₁' + A₂' * B₂' by
    linarith [show A₁ * B₁ < chevetSapharBlochNorm p γ₁ + ε / 4 from hr₁,
      show A₂ * B₂ < chevetSapharBlochNorm p γ₂ + ε / 4 from hr₂]
  have build_bound (r s : ℝ) (hr_pos : 0 < r) (hs_pos : 0 < s) :
      chevetSapharBlochNorm p (γ₁ + γ₂) ≤
        pSummingRHS (conjExponent p)
          (Fin.addCases (fun i ↦ ((r⁻¹ : ℝ) : ℂ) * lam₁ i) (fun j ↦ ((s⁻¹ : ℝ) : ℂ) * lam₂ j))
          (Fin.addCases z₁ z₂) *
        lpFinNorm p (Fin.addCases (fun i ↦ (r : ℂ) • x₁ i) (fun j ↦ (s : ℂ) • x₂ j)) := by
    refine chevetSapharBlochNorm_le_of_rep p _ _ _ ?_
    rw [isMoleculeRep_iff, Submodule.coe_add, (isMoleculeRep_iff γ₁ lam₁ z₁ x₁).mp hrep₁,
      (isMoleculeRep_iff γ₂ lam₂ z₂ x₂).mp hrep₂, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.addCases_left, blochAtomTensor_smul_right, smul_smul]
      congr 1
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      rw [Complex.ofReal_inv]; field_simp [hr_ne]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.addCases_right, blochAtomTensor_smul_right, smul_smul]
      congr 1
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      rw [Complex.ofReal_inv]; field_simp [hs_ne]
  by_cases hp1 : p = 1
  · subst hp1
    have h1 := build_bound A₁' A₂' hA₁'_pos hA₂'_pos
    have hA_le : pSummingRHS (conjExponent 1)
        (Fin.addCases (fun i ↦ ((A₁'⁻¹ : ℝ) : ℂ) * lam₁ i)
          (fun j ↦ ((A₂'⁻¹ : ℝ) : ℂ) * lam₂ j))
        (Fin.addCases z₁ z₂) ≤ 1 := by
      rw [conjExponent_one]
      refine (pSummingRHS_addCases_le ∞ _ z₁ _ z₂).trans ?_
      simp only [ite_true, pSummingRHS_smul_left,
        Complex.norm_of_nonneg (inv_nonneg.mpr hA₁'_pos.le),
        Complex.norm_of_nonneg (inv_nonneg.mpr hA₂'_pos.le)]
      have h1' : A₁'⁻¹ * pSummingRHS ∞ lam₁ z₁ ≤ 1 := by
        rw [inv_mul_le_iff₀ hA₁'_pos, mul_one, ← conjExponent_one]; dsimp [A₁', A₁]; linarith
      have h2' : A₂'⁻¹ * pSummingRHS ∞ lam₂ z₂ ≤ 1 := by
        rw [inv_mul_le_iff₀ hA₂'_pos, mul_one, ← conjExponent_one]; dsimp [A₂', A₂]; linarith
      exact max_le h1' h2'
    have hB_le : lpFinNorm 1
        (Fin.addCases (fun i ↦ (A₁' : ℂ) • x₁ i) (fun j ↦ (A₂' : ℂ) • x₂ j)) ≤
        A₁' * B₁' + A₂' * B₂' := by
      refine (lpFinNorm_addCases_le 1 _ _).trans ?_
      simp only [ENNReal.one_ne_top, ite_false, ENNReal.toReal_one, Real.rpow_one,
        div_self one_ne_zero]
      have hB1 : lpFinNorm 1 (fun i : Fin n ↦ (A₁' : ℂ) • x₁ i) ≤ A₁' * B₁' := by
        rw [lpFinNorm_of_ne_top ENNReal.one_ne_top]
        simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero, norm_smul,
          Complex.norm_of_nonneg hA₁'_pos.le, ← Finset.mul_sum]
        have hsum1 : (∑ i : Fin n, ‖x₁ i‖) = B₁ := by
          dsimp [B₁]; rw [lpFinNorm_of_ne_top ENNReal.one_ne_top]; simp
        rw [hsum1]; nlinarith [show B₁ ≤ B₁' by dsimp [B₁']; linarith]
      have hB2 : lpFinNorm 1 (fun j : Fin m ↦ (A₂' : ℂ) • x₂ j) ≤ A₂' * B₂' := by
        rw [lpFinNorm_of_ne_top ENNReal.one_ne_top]
        simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero, norm_smul,
          Complex.norm_of_nonneg hA₂'_pos.le, ← Finset.mul_sum]
        have hsum2 : (∑ j : Fin m, ‖x₂ j‖) = B₂ := by
          dsimp [B₂]; rw [lpFinNorm_of_ne_top ENNReal.one_ne_top]; simp
        rw [hsum2]; nlinarith [show B₂ ≤ B₂' by dsimp [B₂']; linarith]
      exact add_le_add hB1 hB2
    calc
      chevetSapharBlochNorm 1 (γ₁ + γ₂)
          ≤ pSummingRHS (conjExponent 1) _ _ * lpFinNorm 1 _ := h1
      _ ≤ 1 * (A₁' * B₁' + A₂' * B₂') :=
            mul_le_mul hA_le hB_le (lpFinNorm_nonneg 1 _) zero_le_one
      _ = A₁' * B₁' + A₂' * B₂' := one_mul _
  by_cases hptop : p = ∞
  · subst hptop
    have h1 := build_bound B₁'⁻¹ B₂'⁻¹ (inv_pos.mpr hB₁'_pos) (inv_pos.mpr hB₂'_pos)
    have hA_le : pSummingRHS (conjExponent ∞)
        (Fin.addCases (fun i ↦ (((B₁'⁻¹)⁻¹ : ℝ) : ℂ) * lam₁ i)
          (fun j ↦ (((B₂'⁻¹)⁻¹ : ℝ) : ℂ) * lam₂ j))
        (Fin.addCases z₁ z₂) ≤ A₁' * B₁' + A₂' * B₂' := by
      rw [conjExponent_top]
      refine (pSummingRHS_addCases_le 1 _ z₁ _ z₂).trans ?_
      simp only [ENNReal.one_ne_top, ite_false, ENNReal.toReal_one, Real.rpow_one,
        div_self one_ne_zero, inv_inv, pSummingRHS_smul_left,
        Complex.norm_of_nonneg hB₁'_pos.le, Complex.norm_of_nonneg hB₂'_pos.le]
      have hA1 : B₁' * pSummingRHS 1 lam₁ z₁ ≤ A₁' * B₁' := by
        have hle : pSummingRHS 1 lam₁ z₁ ≤ A₁' := by
          rw [← conjExponent_top]; dsimp [A₁', A₁]; linarith
        nlinarith
      have hA2 : B₂' * pSummingRHS 1 lam₂ z₂ ≤ A₂' * B₂' := by
        have hle : pSummingRHS 1 lam₂ z₂ ≤ A₂' := by
          rw [← conjExponent_top]; dsimp [A₂', A₂]; linarith
        nlinarith
      exact add_le_add hA1 hA2
    have hB_le : lpFinNorm ∞
        (Fin.addCases (fun i ↦ ((B₁'⁻¹ : ℝ) : ℂ) • x₁ i)
          (fun j ↦ ((B₂'⁻¹ : ℝ) : ℂ) • x₂ j)) ≤ 1 := by
      refine (lpFinNorm_addCases_le ∞ _ _).trans ?_
      simp only [ite_true, lpFinNorm_top, norm_smul,
        Complex.norm_of_nonneg (inv_nonneg.mpr hB₁'_pos.le),
        Complex.norm_of_nonneg (inv_nonneg.mpr hB₂'_pos.le)]
      have h1' : (⨆ i : Fin n, B₁'⁻¹ * ‖x₁ i‖) ≤ 1 := by
        cases isEmpty_or_nonempty (Fin n)
        · simp
        · refine ciSup_le fun i ↦ (inv_mul_le_iff₀ hB₁'_pos).mpr ?_
          have hle_i : ‖x₁ i‖ ≤ B₁ := by
            dsimp [B₁]; rw [lpFinNorm_top]
            exact le_ciSup (f := fun i : Fin n ↦ ‖x₁ i‖) (Set.toFinite _).bddAbove i
          dsimp [B₁']; linarith
      have h2' : (⨆ j : Fin m, B₂'⁻¹ * ‖x₂ j‖) ≤ 1 := by
        cases isEmpty_or_nonempty (Fin m)
        · simp
        · refine ciSup_le fun j ↦ (inv_mul_le_iff₀ hB₂'_pos).mpr ?_
          have hle_j : ‖x₂ j‖ ≤ B₂ := by
            dsimp [B₂]; rw [lpFinNorm_top]
            exact le_ciSup (f := fun j : Fin m ↦ ‖x₂ j‖) (Set.toFinite _).bddAbove j
          dsimp [B₂']; linarith
      exact max_le h1' h2'
    calc
      chevetSapharBlochNorm ∞ (γ₁ + γ₂)
          ≤ pSummingRHS (conjExponent ∞) _ _ * lpFinNorm ∞ _ := h1
      _ ≤ (A₁' * B₁' + A₂' * B₂') * 1 :=
            mul_le_mul hA_le hB_le (lpFinNorm_nonneg ∞ _) (by positivity)
      _ = A₁' * B₁' + A₂' * B₂' := mul_one _
  have hconj := toReal_conjExponent_holderConjugate (p := p) hp1 hptop
  have hqtop : conjExponent p ≠ ∞ := by
    intro htop; have h0 := hconj.symm.pos; rw [htop, ENNReal.toReal_top] at h0; exact lt_irrefl 0 h0
  have hpr0 : 0 < p.toReal := hconj.pos
  have hqr0 : 0 < (conjExponent p).toReal := hconj.symm.pos
  let pr : ℝ := p.toReal
  let qr : ℝ := (conjExponent p).toReal
  let r : ℝ := A₁' ^ (1 / pr) * B₁' ^ (-1 / qr)
  let s : ℝ := A₂' ^ (1 / pr) * B₂' ^ (-1 / qr)
  have hr_pos : 0 < r := mul_pos (Real.rpow_pos_of_pos hA₁'_pos _) (Real.rpow_pos_of_pos hB₁'_pos _)
  have hs_pos : 0 < s := mul_pos (Real.rpow_pos_of_pos hA₂'_pos _) (Real.rpow_pos_of_pos hB₂'_pos _)
  have hinv_sum : 1 / qr + 1 / pr = 1 := by
    have := hconj.inv_add_inv_eq_one
    linarith [show pr⁻¹ = 1 / pr from inv_eq_one_div pr, show qr⁻¹ = 1 / qr from inv_eq_one_div qr]
  have hA_pow₁ : (r⁻¹ * A₁') ^ qr = A₁' * B₁' := by
    have h1 : r⁻¹ * A₁' = (A₁' * B₁') ^ (1 / qr) := by
      dsimp only [r]
      rw [mul_inv, ← Real.rpow_neg hA₁'_pos.le, ← Real.rpow_neg hB₁'_pos.le, neg_div, neg_neg,
        mul_comm (A₁' ^ (-(1 / pr))), mul_assoc]
      have hA_comb : A₁' ^ (-(1 / pr)) * A₁' = A₁' ^ (1 / qr) := by
        have h1' : A₁' ^ (-(1 / pr)) * A₁' = A₁' ^ (-(1 / pr)) * A₁' ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        rw [h1', ← Real.rpow_add hA₁'_pos]; congr 1; linarith [hinv_sum]
      rw [hA_comb, mul_comm, Real.mul_rpow hA₁'_pos.le hB₁'_pos.le]
    rw [h1, one_div, Real.rpow_inv_rpow (by positivity) hqr0.ne']
  have hA_pow₂ : (s⁻¹ * A₂') ^ qr = A₂' * B₂' := by
    have h2 : s⁻¹ * A₂' = (A₂' * B₂') ^ (1 / qr) := by
      dsimp only [s]
      rw [mul_inv, ← Real.rpow_neg hA₂'_pos.le, ← Real.rpow_neg hB₂'_pos.le, neg_div, neg_neg,
        mul_comm (A₂' ^ (-(1 / pr))), mul_assoc]
      have hA_comb : A₂' ^ (-(1 / pr)) * A₂' = A₂' ^ (1 / qr) := by
        have h1' : A₂' ^ (-(1 / pr)) * A₂' = A₂' ^ (-(1 / pr)) * A₂' ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        rw [h1', ← Real.rpow_add hA₂'_pos]; congr 1; linarith [hinv_sum]
      rw [hA_comb, mul_comm, Real.mul_rpow hA₂'_pos.le hB₂'_pos.le]
    rw [h2, one_div, Real.rpow_inv_rpow (by positivity) hqr0.ne']
  have hB_pow₁ : (r * B₁') ^ pr = A₁' * B₁' := by
    have h1 : r * B₁' = (A₁' * B₁') ^ (1 / pr) := by
      dsimp only [r]
      rw [mul_assoc]
      have hB_comb : B₁' ^ (-1 / qr) * B₁' = B₁' ^ (1 / pr) := by
        have h1' : B₁' ^ (-1 / qr) * B₁' = B₁' ^ (-1 / qr) * B₁' ^ (1 : ℝ) := by rw [Real.rpow_one]
        rw [h1', ← Real.rpow_add hB₁'_pos]; congr 1
        linarith [hinv_sum, show -1 / qr = -(1 / qr) by ring]
      rw [hB_comb, Real.mul_rpow hA₁'_pos.le hB₁'_pos.le]
    rw [h1, one_div, Real.rpow_inv_rpow (by positivity) hpr0.ne']
  have hB_pow₂ : (s * B₂') ^ pr = A₂' * B₂' := by
    have h2 : s * B₂' = (A₂' * B₂') ^ (1 / pr) := by
      dsimp only [s]
      rw [mul_assoc]
      have hB_comb : B₂' ^ (-1 / qr) * B₂' = B₂' ^ (1 / pr) := by
        have h1' : B₂' ^ (-1 / qr) * B₂' = B₂' ^ (-1 / qr) * B₂' ^ (1 : ℝ) := by rw [Real.rpow_one]
        rw [h1', ← Real.rpow_add hB₂'_pos]; congr 1
        linarith [hinv_sum, show -1 / qr = -(1 / qr) by ring]
      rw [hB_comb, Real.mul_rpow hA₂'_pos.le hB₂'_pos.le]
    rw [h2, one_div, Real.rpow_inv_rpow (by positivity) hpr0.ne']
  have hA_le : pSummingRHS (conjExponent p)
      (Fin.addCases (fun i ↦ ((r⁻¹ : ℝ) : ℂ) * lam₁ i) (fun j ↦ ((s⁻¹ : ℝ) : ℂ) * lam₂ j))
      (Fin.addCases z₁ z₂) ≤ (A₁' * B₁' + A₂' * B₂') ^ (1 / qr) := by
    refine (pSummingRHS_addCases_le (conjExponent p) _ z₁ _ z₂).trans ?_
    simp only [hqtop, ite_false, pSummingRHS_smul_left,
      Complex.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      Complex.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    refine Real.rpow_le_rpow (by positivity) ?_ (div_nonneg zero_le_one hqr0.le)
    have h1 : (r⁻¹ * pSummingRHS (conjExponent p) lam₁ z₁) ^ qr ≤ A₁' * B₁' :=
      (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (by dsimp [A₁']; linarith) (inv_nonneg.mpr hr_pos.le))
        hqr0.le).trans_eq hA_pow₁
    have h2 : (s⁻¹ * pSummingRHS (conjExponent p) lam₂ z₂) ^ qr ≤ A₂' * B₂' :=
      (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (by dsimp [A₂']; linarith) (inv_nonneg.mpr hs_pos.le))
        hqr0.le).trans_eq hA_pow₂
    exact add_le_add h1 h2
  have hB_le : lpFinNorm p
      (Fin.addCases (fun i ↦ (r : ℂ) • x₁ i) (fun j ↦ (s : ℂ) • x₂ j)) ≤
      (A₁' * B₁' + A₂' * B₂') ^ (1 / pr) := by
    refine (lpFinNorm_addCases_le p _ _).trans ?_
    simp only [hptop, ite_false]
    have hB1_eq : lpFinNorm p (fun i ↦ (r : ℂ) • x₁ i) = r * B₁ := by
      rw [lpFinNorm_of_ne_top hptop]
      change (∑ i : Fin n, ‖(r : ℂ) • x₁ i‖ ^ pr) ^ (1 / pr) = r * B₁
      have hterm (i : Fin n) : ‖(r : ℂ) • x₁ i‖ ^ pr = r ^ pr * ‖x₁ i‖ ^ pr := by
        rw [norm_smul, Complex.norm_of_nonneg hr_pos.le, Real.mul_rpow hr_pos.le (norm_nonneg _)]
      simp only [hterm, ← Finset.mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg hr_pos.le _) (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ← Real.rpow_mul hr_pos.le, mul_one_div_cancel hpr0.ne', Real.rpow_one]
      dsimp only [B₁]; rw [lpFinNorm_of_ne_top hptop]
    have hB2_eq : lpFinNorm p (fun j ↦ (s : ℂ) • x₂ j) = s * B₂ := by
      rw [lpFinNorm_of_ne_top hptop]
      change (∑ j : Fin m, ‖(s : ℂ) • x₂ j‖ ^ pr) ^ (1 / pr) = s * B₂
      have hterm (j : Fin m) : ‖(s : ℂ) • x₂ j‖ ^ pr = s ^ pr * ‖x₂ j‖ ^ pr := by
        rw [norm_smul, Complex.norm_of_nonneg hs_pos.le, Real.mul_rpow hs_pos.le (norm_nonneg _)]
      simp only [hterm, ← Finset.mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg hs_pos.le _) (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ← Real.rpow_mul hs_pos.le, mul_one_div_cancel hpr0.ne', Real.rpow_one]
      dsimp only [B₂]; rw [lpFinNorm_of_ne_top hptop]
    rw [hB1_eq, hB2_eq]
    refine Real.rpow_le_rpow (by positivity) ?_ (div_nonneg zero_le_one hpr0.le)
    have h1 : (r * B₁) ^ pr ≤ A₁' * B₁' :=
      (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (by dsimp [B₁']; linarith) hr_pos.le)
        hpr0.le).trans_eq hB_pow₁
    have h2 : (s * B₂) ^ pr ≤ A₂' * B₂' :=
      (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (by dsimp [B₂']; linarith) hs_pos.le)
        hpr0.le).trans_eq hB_pow₂
    exact add_le_add h1 h2
  have hS_pos : 0 < A₁' * B₁' + A₂' * B₂' := by positivity
  calc
    chevetSapharBlochNorm p (γ₁ + γ₂)
        ≤ pSummingRHS (conjExponent p) _ _ * lpFinNorm p _ := build_bound r s hr_pos hs_pos
    _ ≤ (A₁' * B₁' + A₂' * B₂') ^ (1 / qr) * (A₁' * B₁' + A₂' * B₂') ^ (1 / pr) :=
          mul_le_mul hA_le hB_le (lpFinNorm_nonneg p _) (by positivity)
    _ = (A₁' * B₁' + A₂' * B₂') ^ (1 / qr + 1 / pr) := (Real.rpow_add hS_pos _ _).symm
    _ = A₁' * B₁' + A₂' * B₂' := by rw [hinv_sum, Real.rpow_one]

/-- Finite Hölder pairing bound: for any $h \in B_{\widehat{\mathcal{B}}(\mathbb{D})}$ and
$x^* \in B_{X^*}$, $|\gamma(h \cdot x^*)| \le d_p^{\widehat{\mathcal{B}}}(\gamma)$ (`main.tex`
lines 863–877). -/
theorem norm_eval_smulVec_le_chevetSapharBlochNorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : VectorBlochMoleculeSpace X) {h : NormBlochSpace ℂ} (hh : ‖h‖ ≤ 1)
    {xStar : StrongDual ℂ X} (hxStar : ‖xStar‖ ≤ 1) :
    ‖γ.1 (NormBlochSpace.smulVec h xStar)‖ ≤ chevetSapharBlochNorm p γ := by
  refine le_csInf (chevetSaphar_set_nonempty p γ) ?_
  rintro _ ⟨n, lam, z, x, hrep, rfl⟩
  rw [(isMoleculeRep_iff γ lam z x).mp hrep, sum_apply]
  have hsum_le : ‖∑ i : Fin n, (lam i • blochAtomTensor (z i).2 (x i))
      (NormBlochSpace.smulVec h xStar)‖ ≤
      ∑ i : Fin n, (‖lam i‖ * ‖deriv h (z i)‖) * ‖x i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [smul_apply, blochAtomTensor_apply_smulVec, smul_eq_mul,
      norm_mul, norm_mul, ← mul_assoc]
    have hx_bd : ‖xStar (x i)‖ ≤ ‖x i‖ :=
      (xStar.le_opNorm (x i)).trans ((mul_le_mul_of_nonneg_right hxStar (norm_nonneg _)).trans_eq
        (one_mul _))
    exact mul_le_mul_of_nonneg_left hx_bd (by positivity)
  exact hsum_le.trans ((holder_pSummingLHS_mul_lpFinNorm p lam z h x).trans
    (mul_le_mul_of_nonneg_right
      (pSummingLHS_le_pSummingRHS (conjExponent p) lam z hh) (lpFinNorm_nonneg p x)))

private lemma norm_eval_smulVec_le_of_crossnorm (α : VectorBlochMoleculeSpace X → ℝ)
    (hunit : ∀ {h : NormBlochSpace ℂ} {xStar : StrongDual ℂ X}, ‖h‖ ≤ 1 → ‖xStar‖ ≤ 1 →
      ∀ γ : VectorBlochMoleculeSpace X, ‖γ.1 (NormBlochSpace.smulVec h xStar)‖ ≤ α γ)
    (g : NormBlochSpace ℂ) (xStar : StrongDual ℂ X) (γ : VectorBlochMoleculeSpace X) :
    ‖γ.1 (NormBlochSpace.smulVec g xStar)‖ ≤ ‖g‖ * ‖xStar‖ * α γ := by
  by_cases hg : g = 0
  · simp [hg, show NormBlochSpace.smulVec (0 : NormBlochSpace ℂ) xStar = 0 by ext; simp]
  by_cases hxStar : xStar = 0
  · simp [hxStar, show NormBlochSpace.smulVec g (0 : StrongDual ℂ X) = 0 by ext; simp]
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hx_pos : 0 < ‖xStar‖ := norm_pos_iff.mpr hxStar
  let g₁ : NormBlochSpace ℂ := ((‖g‖⁻¹ : ℝ) : ℂ) • g
  let xStar₁ : StrongDual ℂ X := ((‖xStar‖⁻¹ : ℝ) : ℂ) • xStar
  have hg₁ : ‖g₁‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
  have hx₁ : ‖xStar₁‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have heq : NormBlochSpace.smulVec g xStar =
      ((‖g‖ * ‖xStar‖ : ℝ) : ℂ) • NormBlochSpace.smulVec g₁ xStar₁ := by
    ext w x; dsimp only [g₁, xStar₁]
    simp only [NormBlochSpace.smul_apply, NormBlochSpace.smulVec_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have hg_ne : (‖g‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg_pos.ne'
    have hx_ne : (‖xStar‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    simp only [Complex.ofReal_inv]
    field_simp [hg_ne, hx_ne]
  rw [heq, map_smul, norm_smul, Complex.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hunit hg₁ hx₁ γ) (by positivity)

/-- Positive definiteness of `chevetSapharBlochNorm p`: $d_p^{\widehat{\mathcal{B}}}(\gamma) = 0
\implies \gamma = 0$ (`Theorem 2.6`, lines 878–883). -/
theorem eq_zero_of_chevetSapharBlochNorm_eq_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {γ : VectorBlochMoleculeSpace X} (h0 : chevetSapharBlochNorm p γ = 0) : γ = 0 := by
  obtain ⟨n, lam, z, x, hrep⟩ := exists_fin_rep_VectorBlochMoleculeSpace γ
  have hpair_zero : ∀ (g : NormBlochSpace ℂ) (xStar : StrongDual ℂ X),
      (∑ i : Fin n, lam i • blochAtomTensor (z i).2 (x i))
        (NormBlochSpace.smulVec g xStar) = 0 := by
    intro g xStar
    rw [← (isMoleculeRep_iff γ lam z x).mp hrep, ← norm_le_zero_iff]
    calc
      ‖γ.1 (NormBlochSpace.smulVec g xStar)‖
          ≤ ‖g‖ * ‖xStar‖ * chevetSapharBlochNorm p γ :=
            norm_eval_smulVec_le_of_crossnorm _
              (fun hh hx γ' ↦ norm_eval_smulVec_le_chevetSapharBlochNorm p γ' hh hx) g xStar γ
      _ = 0 := by rw [h0, mul_zero]
  have hfib := sum_filter_smul_eq_of_forall_smulVec_eq_zero_cs lam z x hpair_zero
  refine Subtype.ext ?_
  rw [(isMoleculeRep_iff γ lam z x).mp hrep]
  ext f
  rw [sum_apply, ZeroMemClass.coe_zero, zero_apply]
  have hgroup : (∑ i : Fin n, (lam i • blochAtomTensor (z i).2 (x i)) f) =
      ∑ w ∈ Finset.univ.image z,
        deriv f w (∑ i ∈ Finset.univ.filter (fun i ↦ z i = w), lam i • x i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image z)
      (fun i _ ↦ Finset.mem_image_of_mem z (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hzi : z i = w := (Finset.mem_filter.mp hi).2
    rw [smul_apply, blochAtomTensor_apply, map_smul, hzi]
  rw [hgroup]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [hfib w, map_zero]

/-- **Definition 2.5 (`main.tex` lines 787–793)**: A norm $\alpha$ on
$\mathrm{lin}(\Gamma(\mathbb{D})) \otimes X$ (nonnegative, definite, $\mathbb{C}$-absolutely
homogeneous, and subadditive) is a *Bloch reasonable crossnorm* if
1. $\alpha(\gamma_z \otimes x) \le \|\gamma_z\| \|x\|$ for all $z \in \mathbb{D}$ and $x \in X$,
2. $|\gamma(g \cdot x^*)| \le p_{\mathcal{B}}(g) \|x^*\| \alpha(\gamma)$ for all
   $g \in \widehat{\mathcal{B}}(\mathbb{D})$, $x^* \in X^*$, and
   $\gamma \in \mathrm{lin}(\Gamma(\mathbb{D})) \otimes X$. -/
def IsBlochReasonableCrossnorm (α : VectorBlochMoleculeSpace X → ℝ) : Prop :=
  (∀ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X),
    α (blochAtomTensorMol hz x) ≤ ‖blochAtom hz‖ * ‖x‖) ∧
  (∀ (g : NormBlochSpace ℂ) (xStar : StrongDual ℂ X) (γ : VectorBlochMoleculeSpace X),
    ‖γ.1 (NormBlochSpace.smulVec g xStar)‖ ≤ ‖g‖ * ‖xStar‖ * α γ) ∧
  (∀ γ : VectorBlochMoleculeSpace X, 0 ≤ α γ) ∧
  (∀ γ : VectorBlochMoleculeSpace X, α γ = 0 → γ = 0) ∧
  (∀ (c : ℂ) (γ : VectorBlochMoleculeSpace X), α (c • γ) = ‖c‖ * α γ) ∧
  (∀ γ₁ γ₂ : VectorBlochMoleculeSpace X, α (γ₁ + γ₂) ≤ α γ₁ + α γ₂)

@[simp, grind =] lemma isBlochReasonableCrossnorm_iff (α : VectorBlochMoleculeSpace X → ℝ) :
    IsBlochReasonableCrossnorm α ↔
      (∀ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X),
        α (blochAtomTensorMol hz x) ≤ ‖blochAtom hz‖ * ‖x‖) ∧
      (∀ (g : NormBlochSpace ℂ) (xStar : StrongDual ℂ X) (γ : VectorBlochMoleculeSpace X),
        ‖γ.1 (NormBlochSpace.smulVec g xStar)‖ ≤ ‖g‖ * ‖xStar‖ * α γ) ∧
      (∀ γ : VectorBlochMoleculeSpace X, 0 ≤ α γ) ∧
      (∀ γ : VectorBlochMoleculeSpace X, α γ = 0 → γ = 0) ∧
      (∀ (c : ℂ) (γ : VectorBlochMoleculeSpace X), α (c • γ) = ‖c‖ * α γ) ∧
      (∀ γ₁ γ₂ : VectorBlochMoleculeSpace X, α (γ₁ + γ₂) ≤ α γ₁ + α γ₂) :=
  Iff.rfl

/-- **Theorem 2.6**: For every $1 \le p \le \infty$,
$d_p^{\widehat{\mathcal{B}}}$ is a Bloch reasonable crossnorm on
$\mathrm{lin}(\Gamma(\mathbb{D})) \otimes X$. -/
theorem isBlochReasonableCrossnorm_chevetSapharBlochNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBlochReasonableCrossnorm (chevetSapharBlochNorm p (X := X)) := by
  refine ⟨fun {z} hz x ↦ ?_,
    norm_eval_smulVec_le_of_crossnorm _
      (fun hh hx γ ↦ norm_eval_smulVec_le_chevetSapharBlochNorm p γ hh hx),
    chevetSapharBlochNorm_nonneg p,
    fun _ ↦ eq_zero_of_chevetSapharBlochNorm_eq_zero p,
    chevetSapharBlochNorm_smul p,
    chevetSapharBlochNorm_add_le p⟩
  have hrep : IsMoleculeRep (blochAtomTensorMol hz x) (fun _ : Fin 1 ↦ 1)
      (fun _ : Fin 1 ↦ ⟨z, hz⟩) (fun _ : Fin 1 ↦ x) := by simp
  exact (chevetSapharBlochNorm_le_of_rep p _ _ _ hrep).trans_eq
    (by rw [pSummingRHS_single_one (conjExponent p) hz, lpFinNorm_single, norm_blochAtom])

end ChevetSaphar

/-- The normed space $\mathrm{lin}(\Gamma(\mathbb{D})) \otimes_{d_p^{\widehat{\mathcal{B}}}} X$
of $X$-valued Bloch molecules equipped with the $p$-Chevet–Saphar Bloch norm (`Theorem 2.6`). -/
structure ChevetSapharMoleculeSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The underlying $X$-valued Bloch molecule in `VectorBlochMoleculeSpace X`. -/
  toMolecule : VectorBlochMoleculeSpace X

namespace ChevetSapharMoleculeSpace

section Instances

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

@[ext] theorem ext {γ₁ γ₂ : ChevetSapharMoleculeSpace p X}
    (h : γ₁.toMolecule = γ₂.toMolecule) : γ₁ = γ₂ := by
  cases γ₁; cases γ₂; congr

@[simp] lemma toMolecule_mk (γ : VectorBlochMoleculeSpace X) :
    (⟨γ⟩ : ChevetSapharMoleculeSpace p X).toMolecule = γ := rfl

@[simp] lemma mk_toMolecule (γ : ChevetSapharMoleculeSpace p X) :
    (⟨γ.toMolecule⟩ : ChevetSapharMoleculeSpace p X) = γ := rfl

noncomputable instance instZero : Zero (ChevetSapharMoleculeSpace p X) where zero := ⟨0⟩
noncomputable instance instAdd : Add (ChevetSapharMoleculeSpace p X) where
  add γ₁ γ₂ := ⟨γ₁.toMolecule + γ₂.toMolecule⟩
noncomputable instance instNeg : Neg (ChevetSapharMoleculeSpace p X) where
  neg γ := ⟨-γ.toMolecule⟩
noncomputable instance instSub : Sub (ChevetSapharMoleculeSpace p X) where
  sub γ₁ γ₂ := ⟨γ₁.toMolecule - γ₂.toMolecule⟩
noncomputable instance instSMulComplex : SMul ℂ (ChevetSapharMoleculeSpace p X) where
  smul c γ := ⟨c • γ.toMolecule⟩
noncomputable instance instSMulReal : SMul ℝ (ChevetSapharMoleculeSpace p X) where
  smul r γ := (r : ℂ) • γ

@[simp] lemma toMolecule_zero : (0 : ChevetSapharMoleculeSpace p X).toMolecule = 0 := rfl
@[simp] lemma toMolecule_add (γ₁ γ₂ : ChevetSapharMoleculeSpace p X) :
    (γ₁ + γ₂).toMolecule = γ₁.toMolecule + γ₂.toMolecule := rfl
@[simp] lemma toMolecule_neg (γ : ChevetSapharMoleculeSpace p X) :
    (-γ).toMolecule = -γ.toMolecule := rfl
@[simp] lemma toMolecule_sub (γ₁ γ₂ : ChevetSapharMoleculeSpace p X) :
    (γ₁ - γ₂).toMolecule = γ₁.toMolecule - γ₂.toMolecule := rfl
@[simp] lemma toMolecule_smul (c : ℂ) (γ : ChevetSapharMoleculeSpace p X) :
    (c • γ).toMolecule = c • γ.toMolecule := rfl
@[simp] lemma toMolecule_smul_real (r : ℝ) (γ : ChevetSapharMoleculeSpace p X) :
    (r • γ).toMolecule = (r : ℂ) • γ.toMolecule := rfl

@[simp] lemma toMolecule_eq_zero_iff (γ : ChevetSapharMoleculeSpace p X) :
    γ.toMolecule = 0 ↔ γ = 0 :=
  ⟨fun h ↦ ext h, fun h ↦ h ▸ toMolecule_zero⟩

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (ChevetSapharMoleculeSpace p X) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _
  norm γ := chevetSapharBlochNorm p γ.toMolecule
  dist γ₁ γ₂ := chevetSapharBlochNorm p (-γ₁.toMolecule + γ₂.toMolecule)
  dist_self γ := by simp
  dist_comm γ₁ γ₂ := by
    have h : -γ₁.toMolecule + γ₂.toMolecule = (-1 : ℂ) • (-γ₂.toMolecule + γ₁.toMolecule) := by
      ext f; simp; ring
    rw [h, chevetSapharBlochNorm_smul, norm_neg, norm_one, one_mul]
  dist_triangle γ₁ γ₂ γ₃ := by
    rw [show -γ₁.toMolecule + γ₃.toMolecule =
      (-γ₁.toMolecule + γ₂.toMolecule) + (-γ₂.toMolecule + γ₃.toMolecule) by abel]
    exact chevetSapharBlochNorm_add_le p _ _
  eq_of_dist_eq_zero {γ₁ γ₂} h := by
    apply ext
    exact neg_add_eq_zero.mp (eq_zero_of_chevetSapharBlochNorm_eq_zero p h)
  dist_eq _ _ := rfl

noncomputable instance instNormedSpaceComplex :
    NormedSpace ℂ (ChevetSapharMoleculeSpace p X) where
  one_smul _ := by apply ext; exact one_smul ℂ _
  mul_smul c₁ c₂ γ := by apply ext; exact mul_smul c₁ c₂ γ.toMolecule
  smul_zero c := by apply ext; exact smul_zero c
  smul_add c γ₁ γ₂ := by apply ext; exact smul_add c γ₁.toMolecule γ₂.toMolecule
  add_smul c₁ c₂ γ := by apply ext; exact add_smul c₁ c₂ γ.toMolecule
  zero_smul γ := by apply ext; exact zero_smul ℂ γ.toMolecule
  norm_smul_le c γ := (chevetSapharBlochNorm_smul p c γ.toMolecule).le

instance instIsScalarTowerRealComplex :
    IsScalarTower ℝ ℂ (ChevetSapharMoleculeSpace p X) where
  smul_assoc r c γ := by apply ext; exact smul_assoc r c γ.toMolecule

noncomputable instance instNormedSpaceReal :
    NormedSpace ℝ (ChevetSapharMoleculeSpace p X) :=
  NormedSpace.restrictScalars ℝ ℂ (ChevetSapharMoleculeSpace p X)

/-- Definitional unfolding of the norm on `ChevetSapharMoleculeSpace p X`. -/
lemma norm_def (γ : ChevetSapharMoleculeSpace p X) :
    ‖γ‖ = chevetSapharBlochNorm p γ.toMolecule := rfl

/-- Definitional unfolding of the distance on `ChevetSapharMoleculeSpace p X`. -/
lemma dist_def (γ₁ γ₂ : ChevetSapharMoleculeSpace p X) :
    dist γ₁ γ₂ = chevetSapharBlochNorm p (-γ₁.toMolecule + γ₂.toMolecule) := rfl

end Instances

/-- The canonical $\mathbb{C}$-linear equivalence between `ChevetSapharMoleculeSpace p X` and
`VectorBlochMoleculeSpace X`. -/
@[expose] noncomputable def toMoleculeLinearEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ChevetSapharMoleculeSpace p X ≃ₗ[ℂ] VectorBlochMoleculeSpace X where
  toFun := toMolecule
  invFun γ := ⟨γ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := toMolecule_add _ _
  map_smul' c γ := toMolecule_smul c γ

section LinearEquivAPI

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

@[simp] lemma toMoleculeLinearEquiv_apply (γ : ChevetSapharMoleculeSpace p X) :
    toMoleculeLinearEquiv p X γ = γ.toMolecule := rfl

@[simp] lemma toMoleculeLinearEquiv_symm_apply (γ : VectorBlochMoleculeSpace X) :
    (toMoleculeLinearEquiv p X).symm γ = ⟨γ⟩ := rfl

end LinearEquivAPI

end ChevetSapharMoleculeSpace

/-! ### 3. End-Point Identifications (`Proposition 2.7`) -/

section ChevetSapharEndPoints

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Proposition 2.7 (`\label{1-nuclear-proj}`, $p = 1$)**: The $1$-Chevet–Saphar Bloch norm
coincides with the atomic projective norm: $d_1^{\widehat{\mathcal{B}}}(\gamma) = \pi(\gamma)$
(`main.tex` lines 905 & 917–932). -/
theorem chevetSapharBlochNorm_one_eq_atomicProjectiveNorm (γ : VectorBlochMoleculeSpace X) :
    chevetSapharBlochNorm 1 γ = atomicProjectiveNorm γ := by
  refine le_antisymm ?_ ?_
  · rw [atomicProjectiveNorm_def γ]
    refine le_csInf (atomicProjectiveNorm_set_nonempty_cs γ) ?_
    rintro _ ⟨n, lam, z, x, hrep, rfl⟩
    have hγ_eq : γ = ∑ i : Fin n, lam i • blochAtomTensorMol (z i).2 (x i) := by
      refine Subtype.ext ?_
      rw [(isMoleculeRep_iff γ lam z x).mp hrep]
      simp
    rw [hγ_eq]
    have htri : ∀ (s : Finset (Fin n)),
        chevetSapharBlochNorm 1 (∑ i ∈ s, lam i • blochAtomTensorMol (z i).2 (x i)) ≤
          ∑ i ∈ s, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact (chevetSapharBlochNorm_zero 1).le
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        refine (chevetSapharBlochNorm_add_le 1 _ _).trans (add_le_add ?_ ih)
        rw [chevetSapharBlochNorm_smul]
        have h1 := (isBlochReasonableCrossnorm_chevetSapharBlochNorm (X := X) 1).1 (z a).2 (x a)
        rw [norm_blochAtom] at h1
        exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)
    exact htri Finset.univ
  · refine le_csInf (chevetSaphar_set_nonempty 1 γ) ?_
    rintro _ ⟨n, lam, z, x, hrep, rfl⟩
    rw [conjExponent_one, lpFinNorm_of_ne_top ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero]
    have hterm (i : Fin n) : ‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2) ≤ pSummingRHS ∞ lam z := by
      have hpos := one_sub_sq_pos_cs (z i).2
      have htest := pSummingLHS_le_pSummingRHS ∞ lam z (g := blochTestFun (z i).2)
        (norm_blochTestFun (z i).2).le
      rw [pSummingLHS_top] at htest
      have hle_i : ‖lam i‖ * ‖deriv (blochTestFun (z i).2) (z i)‖ ≤
          ⨆ j : Fin n, ‖lam j‖ * ‖deriv (blochTestFun (z i).2) (z j)‖ :=
        le_ciSup (f := fun j : Fin n ↦ ‖lam j‖ * ‖deriv (blochTestFun (z i).2) (z j)‖)
          (Set.toFinite _).bddAbove i
      rw [deriv_blochTestFun_self (z i).2, norm_inv, Complex.norm_of_nonneg hpos.le,
        ← div_eq_mul_inv] at hle_i
      exact hle_i.trans htest
    calc
      atomicProjectiveNorm γ ≤ ∑ i : Fin n, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖ :=
        atomicProjectiveNorm_le_of_rep lam z x hrep
      _ ≤ ∑ i : Fin n, pSummingRHS ∞ lam z * ‖x i‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hterm i) (norm_nonneg _)
      _ = pSummingRHS ∞ lam z * ∑ i : Fin n, ‖x i‖ := (Finset.mul_sum _ _ _).symm

/-- **Proposition 2.7 (`\label{1-nuclear-proj}`, $p = \infty$)**:
$d_\infty^{\widehat{\mathcal{B}}}(\gamma) = \inf \left\{ \sup_{g \in B_{\widehat{\mathcal{B}}
(\mathbb{D})}} \sum_{i=1}^n |\lambda_i| |g'(z_i)| \|x_i\| : \gamma = \sum_{i=1}^n \lambda_i
(\gamma_{z_i} \otimes x_i) \right\}$ (`main.tex` lines 910 & 934–950). -/
theorem chevetSapharBlochNorm_top_eq (γ : VectorBlochMoleculeSpace X) :
    chevetSapharBlochNorm ∞ γ =
      sInf {r : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X),
        IsMoleculeRep γ lam z x ∧ r = pSummingRHS 1 (fun i ↦ lam i * (‖x i‖ : ℂ)) z} := by
  have hne : {r : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X),
      IsMoleculeRep γ lam z x ∧ r = pSummingRHS 1 (fun i ↦ lam i * (‖x i‖ : ℂ)) z}.Nonempty := by
    obtain ⟨n, lam, z, x, hrep⟩ := exists_fin_rep_VectorBlochMoleculeSpace γ
    exact ⟨_, ⟨n, lam, z, x, hrep, rfl⟩⟩
  have hbdd : BddBelow {r : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1)
      (x : Fin n → X), IsMoleculeRep γ lam z x ∧
        r = pSummingRHS 1 (fun i ↦ lam i * (‖x i‖ : ℂ)) z} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, lam, z, x, _, rfl⟩
    exact pSummingRHS_nonneg 1 _ z
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro _ ⟨n, lam, z, x, hrep, rfl⟩
    let lam' : Fin n → ℂ := fun i ↦ lam i * (‖x i‖ : ℂ)
    let x' : Fin n → X := fun i ↦ ((‖x i‖⁻¹ : ℝ) : ℂ) • x i
    have hrep' : IsMoleculeRep γ lam' z x' := by
      rw [isMoleculeRep_iff, (isMoleculeRep_iff γ lam z x).mp hrep]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hxi : x i = 0
      · simp [lam', x', hxi]
      · have hnpos : 0 < ‖x i‖ := norm_pos_iff.mpr hxi
        have hne_c : (‖x i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnpos.ne'
        dsimp only [lam', x']
        rw [blochAtomTensor_smul_right, smul_smul]; congr 1
        rw [Complex.ofReal_inv]; field_simp [hne_c]
    have hx'_le : lpFinNorm ∞ x' ≤ 1 := by
      rw [lpFinNorm_top]
      cases isEmpty_or_nonempty (Fin n)
      · simp
      · refine ciSup_le fun i ↦ ?_
        by_cases hxi : x i = 0
        · simp [x', hxi]
        · have hnpos : 0 < ‖x i‖ := norm_pos_iff.mpr hxi
          dsimp only [x']
          rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hnpos.le),
            inv_mul_cancel₀ hnpos.ne']
    calc
      chevetSapharBlochNorm ∞ γ
          ≤ pSummingRHS (conjExponent ∞) lam' z * lpFinNorm ∞ x' :=
            chevetSapharBlochNorm_le_of_rep ∞ lam' z x' hrep'
      _ ≤ pSummingRHS 1 lam' z * 1 := by
            rw [conjExponent_top]
            exact mul_le_mul_of_nonneg_left hx'_le (pSummingRHS_nonneg 1 lam' z)
      _ = pSummingRHS 1 (fun i ↦ lam i * (‖x i‖ : ℂ)) z := mul_one _
  · refine le_csInf (chevetSaphar_set_nonempty ∞ γ) ?_
    rintro _ ⟨n, lam, z, x, hrep, rfl⟩
    rw [conjExponent_top]
    have hle : pSummingRHS 1 (fun i ↦ lam i * (‖x i‖ : ℂ)) z ≤
        pSummingRHS 1 lam z * lpFinNorm ∞ x := by
      rw [pSummingRHS_def]
      refine ciSup_le fun g ↦ ?_
      rw [pSummingLHS_of_ne_top ENNReal.one_ne_top]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero]
      cases isEmpty_or_nonempty (Fin n)
      · simp only [Finset.univ_eq_empty, Finset.sum_empty]
        exact mul_nonneg (pSummingRHS_nonneg 1 lam z) (lpFinNorm_nonneg ∞ x)
      · calc
          ∑ i : Fin n, ‖lam i * (‖x i‖ : ℂ)‖ * ‖deriv g.1 (z i)‖
              ≤ ∑ i : Fin n, (‖lam i‖ * ‖deriv g.1 (z i)‖) * lpFinNorm ∞ x := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), lpFinNorm_top]
                calc
                  ‖lam i‖ * ‖x i‖ * ‖deriv g.1 (z i)‖
                      = (‖lam i‖ * ‖deriv g.1 (z i)‖) * ‖x i‖ := by ring
                  _ ≤ (‖lam i‖ * ‖deriv g.1 (z i)‖) * (⨆ j : Fin n, ‖x j‖) :=
                        mul_le_mul_of_nonneg_left
                          (le_ciSup (f := fun j : Fin n ↦ ‖x j‖) (Set.toFinite _).bddAbove i)
                          (by positivity)
          _ = (∑ i : Fin n, ‖lam i‖ * ‖deriv g.1 (z i)‖) * lpFinNorm ∞ x :=
                (Finset.sum_mul _ _ _).symm
          _ ≤ pSummingRHS 1 lam z * lpFinNorm ∞ x := by
                have hg := pSummingLHS_le_pSummingRHS 1 lam z (mem_closedBall_zero_iff.mp g.2)
                rw [pSummingLHS_of_ne_top ENNReal.one_ne_top] at hg
                simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero] at hg
                exact mul_le_mul_of_nonneg_right hg (lpFinNorm_nonneg ∞ x)
    exact (csInf_le hbdd ⟨n, lam, z, x, hrep, rfl⟩).trans hle

end ChevetSapharEndPoints

end Papers.arxiv_2308_03491
