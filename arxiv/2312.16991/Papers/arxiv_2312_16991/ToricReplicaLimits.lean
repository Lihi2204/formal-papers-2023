module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchen Zhao, Dong E. Liu, "Extracting
   Error Thresholds through the Framework of Approximate Quantum Error Correction Condition",
   arXiv:2312.16991 (v1), https://arxiv.org/abs/2312.16991, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.043258. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16991/README.md.
-/

public import Papers.arxiv_2312_16991.ToricReplicaTraces

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Toric Code RBIM Limit, Paramagnetic Limit, Errata, and Zero-Field Form

Formalizes the asymptotic and special-parameter regimes of the replica statistical-mechanical
model for the imperfectly POVM-prepared 2D toric code under single-qubit bit-flip noise:

1. **Zero-temperature RBIM limit (`β → +∞`)**: `toricRBIMPartition`,
   `toricRBIMSameLogicalPartition`, and `tendsto_toricRenyiAqecRelEnt_atTop_rbim` (SI Eqs.
   S86–S88).
2. **Paramagnetic limit (`β = 0`)**: exact partition function `toricReplicaZ_zero`, exact
   expectation `toricReplicaExpect_zero_toricLogicalMatchFactor`, exact Rényi AQEC relative entropy
   `toricRenyiAqecRelEnt_zero`, thermodynamic `L → ∞` limit `2 log 2`
   (`tendsto_toricRenyiAqecRelEnt_zero_atTop`), and explicit counterexamples refuting SI Eqs.
   (S89) and (S90) (`counterexample_si_eq_S89`, `counterexample_si_eq_S90`).
3. **Zero-field 1D replica Ising form (`h = 0`)**: `toricReplicaH_field_zero` (SI Eq. S92).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16991.toricRBIMPartition`, `toricRBIMSameLogicalPartition`,
  `tendsto_toricRenyiAqecRelEnt_atTop_rbim`: zero-temperature `β → +∞` RBIM limit (SI Eqs.
  S86–S88).
- `Papers.arxiv_2312_16991.toricReplicaZ_zero`,
  `toricReplicaExpect_zero_toricLogicalMatchFactor`, `toricRenyiAqecRelEnt_zero`,
  `tendsto_toricRenyiAqecRelEnt_zero_atTop`, `counterexample_si_eq_S89`,
  `counterexample_si_eq_S90`: paramagnetic `β = 0` regime and errata counterexamples (SI Eqs.
  S89–S91).
- `Papers.arxiv_2312_16991.toricReplicaH_field_zero`: zero-field replica Hamiltonian (SI Eq.
  S92).

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Supplemental
Information Sec. SIII, Eqs. (S86)–(S92).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### RBIM Limit, Paramagnetic Limit, Errata, and Zero-Field Form -/

/-- Zero-temperature RBIM replica partition function restricting configurations to identical
plaquette syndromes across all replicas (SI Eq. S86). -/
def toricRBIMPartition (L R : ℕ) [NeZero L] [NeZero R] (h : ℝ) : ℝ :=
  ∑ η : Fin R → ToricConfig L,
    if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
    then Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e))
    else 0

/-- Definitional expansion of `toricRBIMPartition`. -/
theorem toricRBIMPartition_def (L R : ℕ) [NeZero L] [NeZero R] (h : ℝ) :
    toricRBIMPartition L R h =
      ∑ η : Fin R → ToricConfig L,
        if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
        then Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e))
        else 0 := by rfl

/-- Strict positivity `0 < toricRBIMPartition L R h`. -/
theorem toricRBIMPartition_pos (L R : ℕ) [NeZero L] [NeZero R] (h : ℝ) :
    0 < toricRBIMPartition L R h := by
  rw [toricRBIMPartition_def]
  refine Finset.sum_pos' (fun η _ ↦ by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) ?_
  refine ⟨fun _ _ ↦ true, Finset.mem_univ _, ?_⟩
  simp [Real.exp_pos]

/-- Zero-temperature RBIM replica partition function restricted to configurations sharing both
plaquette syndromes and logical homology classes across replicas (SI Eq. S88). -/
def toricRBIMSameLogicalPartition (L R : ℕ) [NeZero L] [NeZero R] (h : ℝ) : ℝ :=
  ∑ η : Fin R → ToricConfig L,
    (if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
    then Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e))
    else 0) * toricLogicalMatchFactor L R η

/-- Definitional expansion of `toricRBIMSameLogicalPartition`. -/
theorem toricRBIMSameLogicalPartition_def (L R : ℕ) [NeZero L] [NeZero R] (h : ℝ) :
    toricRBIMSameLogicalPartition L R h =
      ∑ η : Fin R → ToricConfig L,
        (if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
        then Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e))
        else 0) * toricLogicalMatchFactor L R η := by rfl

/-- Strict positivity `0 < toricRBIMSameLogicalPartition L R h`. -/
theorem toricRBIMSameLogicalPartition_pos (L R : ℕ) [NeZero L] [NeZero R] (h : ℝ) :
    0 < toricRBIMSameLogicalPartition L R h := by
  rw [toricRBIMSameLogicalPartition_def]
  refine Finset.sum_pos' (fun η _ ↦ mul_nonneg
      (by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])
      (toricLogicalMatchFactor_nonneg L R η)) ?_
  refine ⟨fun _ _ ↦ true, Finset.mem_univ _, ?_⟩
  simp [Real.exp_pos]

/-- Strict bound `|Real.tanh x| < 1` for all `x : ℝ`. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  have habs_sinh : |Real.sinh x| < Real.cosh x := by
    rw [abs_lt]
    have h1 : 0 < Real.cosh x + Real.sinh x := by rw [Real.cosh_add_sinh]; exact Real.exp_pos x
    have h2 : 0 < Real.cosh x - Real.sinh x := by
      have hsub := Real.cosh_add_sinh (-x)
      rw [Real.cosh_neg, Real.sinh_neg] at hsub
      linarith [Real.exp_pos (-x)]
    exact ⟨by linarith, by linarith⟩
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x)]
  exact (div_lt_one (Real.cosh_pos x)).mpr habs_sinh

/-- Nonnegativity `0 ≤ Real.tanh x` for `0 ≤ x`. -/
theorem tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

private lemma tendsto_inv_cosh_atTop :
    Filter.Tendsto (fun β : ℝ ↦ (Real.cosh β)⁻¹) Filter.atTop (nhds 0) := by
  have hge : ∀ β : ℝ, Real.exp β / 2 ≤ Real.cosh β := fun β ↦ by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-β)]
  have hle : ∀ β : ℝ, (Real.cosh β)⁻¹ ≤ 2 * Real.exp (-β) := fun β ↦ by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp β / 2 := by positivity
    calc (Real.cosh β)⁻¹ ≤ (Real.exp β / 2)⁻¹ := inv_anti₀ hpos (hge β)
      _ = 2 * (Real.exp β)⁻¹ := by rw [inv_div, div_eq_mul_inv, mul_comm]
  have htop : Filter.Tendsto (fun β : ℝ ↦ 2 * Real.exp (-β)) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun β ↦ inv_nonneg.mpr (Real.cosh_pos β).le) hle

private lemma tendsto_normalized_replicaWeight (L R : ℕ) [NeZero L] [NeZero R] (h : ℝ)
    (η : Fin R → ToricConfig L) :
    Filter.Tendsto (fun β : ℝ ↦
      (Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) * (1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹ *
        Real.exp (-toricReplicaH L R β h η))
      Filter.atTop
      (nhds (if ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
        then Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e))
        else 0)) := by
  have hL1 : 1 ≤ L ^ 2 := by
    have : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    nlinarith
  have hR1 : 1 ≤ R := Nat.pos_of_ne_zero (NeZero.ne R)
  let d : Fin R → ℕ := fun α ↦
    (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card
  have hrew : ∀ β : ℝ,
      (Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) * (1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹ *
        Real.exp (-toricReplicaH L R β h η) =
      Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) *
        ∏ α : Fin R,
          ((Real.cosh β ^ d α)⁻¹ *
            ((1 + Real.tanh β ^ (L ^ 2) *
              (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
                then 1 else 0)) /
              (1 + Real.tanh β ^ (L ^ 2)))) := fun β ↦ by
    have h1 : 0 < Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) :=
      pow_pos (Real.sqrt_pos.mpr (Real.cosh_pos β)) _
    have h2 : 0 < (1 + Real.tanh β ^ (L ^ 2)) ^ R :=
      pow_pos (one_add_tanh_pow_pos hL1 β) _
    rw [exp_neg_toricReplicaH_eq, ← mul_assoc, inv_mul_cancel₀ (mul_pos h1 h2).ne', one_mul,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hexp_sum : (∏ α : Fin R,
        Real.exp (h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e))) =
        Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) := by
      rw [← Real.exp_sum, Finset.mul_sum]
    rw [hexp_sum, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
  simp_rw [hrew]
  by_cases hcond :
      ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
  · have hconst : ∀ β : ℝ,
        Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) *
          ∏ α : Fin R,
            ((Real.cosh β ^ d α)⁻¹ *
              ((1 + Real.tanh β ^ (L ^ 2) *
                (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
                  then 1 else 0)) /
                (1 + Real.tanh β ^ (L ^ 2)))) =
        Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) :=
      fun β ↦ by
        have h1 : ∀ α : Fin R,
            (Real.cosh β ^ d α)⁻¹ *
              ((1 + Real.tanh β ^ (L ^ 2) *
                (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
                  then 1 else 0)) /
                (1 + Real.tanh β ^ (L ^ 2))) = 1 := fun α ↦ by
          have hc : coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1))) :=
            (coboundary_cOfSpin_eq_iff (η α) (η (α + 1))).mpr (hcond α)
          have hd0 : d α = 0 := by
            dsimp only [d]
            rw [(coboundary_symmDiff_eq_empty_iff _ _).mpr hc, Finset.card_empty]
          rw [hd0, pow_zero, inv_one, one_mul,
            ite_eq_left_iff.mpr (fun hnot ↦ (hnot hc).elim), mul_one,
            div_self (one_add_tanh_pow_pos hL1 β).ne']
        simp only [h1, Finset.prod_const_one, mul_one]
    simp_rw [hconst, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hcond).elim)]
    exact tendsto_const_nhds
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
    push Not at hcond
    obtain ⟨α₀, p₀, hp₀⟩ := hcond
    have hd_pos : 1 ≤ d α₀ := by
      rw [Nat.succ_le_iff, Finset.card_pos, Finset.nonempty_iff_ne_empty, ne_eq,
        coboundary_symmDiff_eq_empty_iff, coboundary_cOfSpin_eq_iff]
      exact fun hall ↦ hp₀ (hall p₀)
    have hupper : ∀ᶠ β : ℝ in Filter.atTop,
        Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) *
          (∏ α : Fin R,
            ((Real.cosh β ^ d α)⁻¹ *
              ((1 + Real.tanh β ^ (L ^ 2) *
                (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
                  then 1 else 0)) /
                (1 + Real.tanh β ^ (L ^ 2))))) ≤
        Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) *
          (Real.cosh β)⁻¹ := by
      refine Filter.eventually_atTop.mpr ⟨0, fun β hβ ↦ ?_⟩
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hfac_le : ∀ α : Fin R,
          0 ≤ (Real.cosh β ^ d α)⁻¹ *
            ((1 + Real.tanh β ^ (L ^ 2) *
              (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
                then 1 else 0)) /
              (1 + Real.tanh β ^ (L ^ 2))) ∧
          (Real.cosh β ^ d α)⁻¹ *
            ((1 + Real.tanh β ^ (L ^ 2) *
              (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
                then 1 else 0)) /
              (1 + Real.tanh β ^ (L ^ 2))) ≤ 1 := fun α ↦ by
        have ht_nn : 0 ≤ Real.tanh β ^ (L ^ 2) := pow_nonneg (tanh_nonneg_of_nonneg hβ) _
        have hratio_nn : 0 ≤ (1 + Real.tanh β ^ (L ^ 2) *
            (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
              then 1 else 0)) /
            (1 + Real.tanh β ^ (L ^ 2)) := by
          split_ifs
          · rw [mul_one, div_self (one_add_tanh_pow_pos hL1 β).ne']; norm_num
          · rw [mul_zero, add_zero]; exact div_nonneg zero_le_one (by linarith)
        have hratio_le : (1 + Real.tanh β ^ (L ^ 2) *
            (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
              then 1 else 0)) /
            (1 + Real.tanh β ^ (L ^ 2)) ≤ 1 := by
          split_ifs
          · rw [mul_one, div_self (one_add_tanh_pow_pos hL1 β).ne']
          · rw [mul_zero, add_zero]; exact div_le_one_of_le₀ (by linarith) (by linarith)
        have hc_le : (Real.cosh β ^ d α)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh β))
        have hc_nn : 0 ≤ (Real.cosh β ^ d α)⁻¹ := by positivity [Real.cosh_pos β]
        refine ⟨mul_nonneg hc_nn hratio_nn, ?_⟩
        exact (mul_le_mul_of_nonneg_left hratio_le hc_nn).trans (by linarith)
      have hα0_le :
          (Real.cosh β ^ d α₀)⁻¹ *
            ((1 + Real.tanh β ^ (L ^ 2) *
              (if coboundary (cOfSpin (η α₀)) = coboundary (cOfSpin (η (α₀ + 1)))
                then 1 else 0)) /
              (1 + Real.tanh β ^ (L ^ 2))) ≤ (Real.cosh β)⁻¹ := by
        have hpow_le : Real.cosh β ≤ Real.cosh β ^ d α₀ := by
          simpa using pow_le_pow_right₀ (Real.one_le_cosh β) hd_pos
        have hc_inv : (Real.cosh β ^ d α₀)⁻¹ ≤ (Real.cosh β)⁻¹ :=
          inv_anti₀ (Real.cosh_pos β) hpow_le
        have ht_nn : 0 ≤ Real.tanh β ^ (L ^ 2) := pow_nonneg (tanh_nonneg_of_nonneg hβ) _
        calc (Real.cosh β ^ d α₀)⁻¹ * _
            ≤ (Real.cosh β ^ d α₀)⁻¹ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity [Real.cosh_pos β])
              split_ifs
              · rw [mul_one, div_self (one_add_tanh_pow_pos hL1 β).ne']
              · rw [mul_zero, add_zero]; exact div_le_one_of_le₀ (by linarith) (by linarith)
          _ ≤ (Real.cosh β)⁻¹ := by rw [mul_one]; exact hc_inv
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ α₀)]
      have herase_le : (∏ α ∈ Finset.univ.erase α₀,
          (Real.cosh β ^ d α)⁻¹ *
            ((1 + Real.tanh β ^ (L ^ 2) *
              (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
                then 1 else 0)) /
              (1 + Real.tanh β ^ (L ^ 2)))) ≤ 1 :=
        Finset.prod_le_one₀ (fun α _ ↦ (hfac_le α).1) (fun α _ ↦ (hfac_le α).2)
      exact (mul_le_of_le_one_right (hfac_le α₀).1 herase_le).trans hα0_le
    have hlower : ∀ᶠ β : ℝ in Filter.atTop,
        0 ≤ Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) *
          ∏ α : Fin R,
            ((Real.cosh β ^ d α)⁻¹ *
              ((1 + Real.tanh β ^ (L ^ 2) *
                (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
                  then 1 else 0)) /
                (1 + Real.tanh β ^ (L ^ 2)))) := by
      refine Filter.Eventually.of_forall fun β ↦ mul_nonneg (Real.exp_pos _).le ?_
      refine Finset.prod_nonneg fun α _ ↦ mul_nonneg (by positivity [Real.cosh_pos β]) ?_
      refine div_nonneg ?_ (one_add_tanh_pow_pos hL1 β).le
      split_ifs
      · simpa using (one_add_tanh_pow_pos hL1 β).le
      · norm_num
    have hlim : Filter.Tendsto (fun β : ℝ ↦
        Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) *
          (Real.cosh β)⁻¹) Filter.atTop (nhds 0) := by
      simpa using tendsto_inv_cosh_atTop.const_mul
        (Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlower hupper

private lemma tendsto_sum_finset_real {ι α : Type*} (s : Finset ι)
    (l : Filter α) (f : ι → α → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Zero-temperature RBIM limit `β → +∞` of the Rényi AQEC relative entropy
(SI Eqs. S86–S88). -/
theorem tendsto_toricRenyiAqecRelEnt_atTop_rbim (L R : ℕ) [NeZero L] [NeZero R] (hL : 2 ≤ L)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun β ↦ toricRenyiAqecRelEnt L R hL β p hp0.le hp1.le) Filter.atTop
      (nhds ((1 - (R : ℝ))⁻¹ *
        Real.log (toricRBIMSameLogicalPartition L R (toricReplicaField p) /
          toricRBIMPartition L R (toricReplicaField p)))) := by
  have hL1 : 1 ≤ L ^ 2 := by nlinarith
  let h := toricReplicaField p
  let normFactor : ℝ → ℝ := fun β ↦
    (Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) * (1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹
  have hden : Filter.Tendsto
      (fun β ↦ ∑ η : Fin R → ToricConfig L,
        normFactor β * Real.exp (-toricReplicaH L R β h η))
      Filter.atTop (nhds (toricRBIMPartition L R h)) := by
    rw [toricRBIMPartition_def]
    exact tendsto_sum_finset_real _ _ _ _ fun η _ ↦ tendsto_normalized_replicaWeight L R h η
  have hnum : Filter.Tendsto
      (fun β ↦ ∑ η : Fin R → ToricConfig L,
        (normFactor β * Real.exp (-toricReplicaH L R β h η)) *
          toricLogicalMatchFactor L R η)
      Filter.atTop (nhds (toricRBIMSameLogicalPartition L R h)) := by
    rw [toricRBIMSameLogicalPartition_def]
    exact tendsto_sum_finset_real _ _ _ _ fun η _ ↦
      (tendsto_normalized_replicaWeight L R h η).mul_const (toricLogicalMatchFactor L R η)
  have hratio : Filter.Tendsto
      (fun β ↦
        (∑ η : Fin R → ToricConfig L,
          (normFactor β * Real.exp (-toricReplicaH L R β h η)) *
            toricLogicalMatchFactor L R η) /
        (∑ η : Fin R → ToricConfig L,
          normFactor β * Real.exp (-toricReplicaH L R β h η)))
      Filter.atTop (nhds (toricRBIMSameLogicalPartition L R h / toricRBIMPartition L R h)) :=
    hnum.div hden (toricRBIMPartition_pos L R h).ne'
  have hlog : Filter.Tendsto
      (fun β ↦ (1 - (R : ℝ))⁻¹ *
        Real.log ((∑ η : Fin R → ToricConfig L,
          (normFactor β * Real.exp (-toricReplicaH L R β h η)) *
            toricLogicalMatchFactor L R η) /
        (∑ η : Fin R → ToricConfig L,
          normFactor β * Real.exp (-toricReplicaH L R β h η))))
      Filter.atTop
      (nhds ((1 - (R : ℝ))⁻¹ *
        Real.log (toricRBIMSameLogicalPartition L R h / toricRBIMPartition L R h))) := by
    refine ((hratio.log ?_).const_mul _)
    exact (div_pos (toricRBIMSameLogicalPartition_pos L R h)
      (toricRBIMPartition_pos L R h)).ne'
  refine hlog.congr fun β ↦ ?_
  rw [toricRenyiAqecRelEnt_eq_log_expect L R hL β p hp0 hp1, toricReplicaExpect_def,
    toricReplicaZ_def]
  have hnf_pos : 0 < normFactor β := by
    have h1 : 0 < Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) :=
      pow_pos (Real.sqrt_pos.mpr (Real.cosh_pos β)) _
    have h2 : 0 < (1 + Real.tanh β ^ (L ^ 2)) ^ R :=
      pow_pos (one_add_tanh_pow_pos hL1 β) _
    exact inv_pos.mpr (mul_pos h1 h2)
  congr 2
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hnf_pos.ne']

/-- Exact paramagnetic (`β = 0`) replica partition function
`Z(0, h) = (2 cosh h) ^ (2 L² R)` (repaired SI Eq. S89). -/
theorem toricReplicaZ_zero (L R : ℕ) [NeZero L] [NeZero R] (h : ℝ) :
    toricReplicaZ L R 0 h = (2 * Real.cosh h) ^ (2 * L ^ 2 * R) := by
  have hL1 : 1 ≤ L ^ 2 := by
    have : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    nlinarith
  have hL0 : L ^ 2 ≠ 0 := by omega
  have hH : ∀ η : Fin R → ToricConfig L,
      Real.exp (-toricReplicaH L R 0 h η) =
        ∏ α : Fin R, ∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (η α e)) :=
    fun η ↦ by
      rw [toricReplicaH_def, neg_neg]
      simp only [Real.cosh_zero, Real.log_one, mul_zero, zero_mul, Real.tanh_zero,
        zero_pow hL0, add_zero, Real.exp_sum]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum, Real.exp_sum]
  rw [toricReplicaZ_def]
  simp_rw [hH]
  have hprod1 : (∑ η : Fin R → ToricConfig L,
      ∏ α : Fin R, ∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (η α e))) =
      ∏ _ : Fin R, ∑ σ : ToricConfig L,
        ∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (σ e)) :=
    (Fintype.prod_sum fun _ (σ : ToricConfig L) ↦
      ∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (σ e))).symm
  have hprod2 : (∑ σ : ToricConfig L,
      ∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (σ e))) =
      ∏ _ : ToricEdge L, ∑ b : Bool, Real.exp (h * ProbabilityTheory.isingSpin b) :=
    (Fintype.prod_sum fun _ (b : Bool) ↦ Real.exp (h * ProbabilityTheory.isingSpin b)).symm
  have hbool : (∑ b : Bool, Real.exp (h * ProbabilityTheory.isingSpin b)) = 2 * Real.cosh h := by
    rw [Fintype.sum_bool, ProbabilityTheory.isingSpin_true, ProbabilityTheory.isingSpin_false,
      mul_one, mul_neg_one, Real.cosh_eq]
    ring
  rw [hprod1, hprod2]
  simp_rw [hbool, Finset.prod_const, Finset.card_univ, card_toricEdge, Fintype.card_fin, ← pow_mul]

private lemma prod_one_add_mul_shift_div_two {R : ℕ} [NeZero R] (f : Fin R → ℝ)
    (hf : ∀ α : Fin R, f α = 1 ∨ f α = -1) :
    (∏ α : Fin R, (1 + f α * f (α + 1)) / 2) =
      (∏ α : Fin R, (1 + f α) / 2) + (∏ α : Fin R, (1 - f α) / 2) := by
  by_cases hconst : ∀ α : Fin R, f α = f (α + 1)
  · have hall : ∀ α : Fin R, f α = f 0 := fun ⟨k, hk⟩ ↦ by
      induction k with
      | zero => rfl
      | succ m ih =>
        have hm : m < R := Nat.lt_of_succ_lt hk
        have hstep := hconst ⟨m, hm⟩
        have hsucc : (⟨m, hm⟩ : Fin R) + 1 = ⟨m + 1, hk⟩ := by
          ext; simp [Fin.add_def, Nat.mod_eq_of_lt hk]
        rw [hsucc] at hstep
        exact hstep.symm.trans (ih hm)
    rcases hf 0 with h0 | h0
    · have hf1 : ∀ α : Fin R, f α = 1 := fun α ↦ (hall α).trans h0
      simp [hf1, NeZero.ne R]
    · have hf1 : ∀ α : Fin R, f α = -1 := fun α ↦ (hall α).trans h0
      simp [hf1, NeZero.ne R]
  · push Not at hconst
    obtain ⟨α₀, hα₀⟩ := hconst
    have hlhs : (∏ α : Fin R, (1 + f α * f (α + 1)) / 2) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ α₀) ?_
      rcases hf α₀ with h1 | h1 <;> rcases hf (α₀ + 1) with h2 | h2
      · exact (hα₀ (h1.trans h2.symm)).elim
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · exact (hα₀ (h1.trans h2.symm)).elim
    have hrhs1 : (∏ α : Fin R, (1 + f α) / 2) = 0 := by
      rcases hf α₀ with h1 | h1 <;> rcases hf (α₀ + 1) with h2 | h2
      · exact (hα₀ (h1.trans h2.symm)).elim
      · exact Finset.prod_eq_zero (Finset.mem_univ (α₀ + 1)) (by rw [h2]; norm_num)
      · exact Finset.prod_eq_zero (Finset.mem_univ α₀) (by rw [h1]; norm_num)
      · exact (hα₀ (h1.trans h2.symm)).elim
    have hrhs2 : (∏ α : Fin R, (1 - f α) / 2) = 0 := by
      rcases hf α₀ with h1 | h1 <;> rcases hf (α₀ + 1) with h2 | h2
      · exact (hα₀ (h1.trans h2.symm)).elim
      · exact Finset.prod_eq_zero (Finset.mem_univ α₀) (by rw [h1]; norm_num)
      · exact Finset.prod_eq_zero (Finset.mem_univ (α₀ + 1)) (by rw [h2]; norm_num)
      · exact (hα₀ (h1.trans h2.symm)).elim
    rw [hlhs, hrhs1, hrhs2, add_zero]

private lemma sum_exp_mul_isingSpinProd (L : ℕ) [NeZero L] (h : ℝ)
    (A : Finset (ToricEdge L)) :
    (∑ σ : ToricConfig L,
      (∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (σ e))) *
        ProbabilityTheory.isingSpinProd A σ) =
      (2 * Real.cosh h) ^ (2 * L ^ 2) * Real.tanh h ^ A.card := by
  have hprod_A : ∀ σ : ToricConfig L,
      (∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (σ e))) *
        ProbabilityTheory.isingSpinProd A σ =
      ∏ e : ToricEdge L,
        Real.exp (h * ProbabilityTheory.isingSpin (σ e)) *
          (if e ∈ A then ProbabilityTheory.isingSpin (σ e) else 1) := fun σ ↦ by
    rw [Finset.prod_mul_distrib, ProbabilityTheory.isingSpinProd_def, Finset.prod_ite_mem,
      Finset.univ_inter]
  simp_rw [hprod_A]
  rw [(Fintype.prod_sum fun e (b : Bool) ↦
    Real.exp (h * ProbabilityTheory.isingSpin b) *
      (if e ∈ A then ProbabilityTheory.isingSpin b else 1)).symm]
  have hfactor : ∀ e : ToricEdge L,
      (∑ b : Bool, Real.exp (h * ProbabilityTheory.isingSpin b) *
        (if e ∈ A then ProbabilityTheory.isingSpin b else 1)) =
      (2 * Real.cosh h) * (if e ∈ A then Real.tanh h else 1) := fun e ↦ by
    rw [Fintype.sum_bool, ProbabilityTheory.isingSpin_true, ProbabilityTheory.isingSpin_false]
    by_cases he : e ∈ A
    · simp only [he, ↓reduceIte, mul_one, mul_neg_one]
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hc : (Real.exp h + Real.exp (-h)) / 2 ≠ 0 := by positivity
      field_simp [hc]
      ring
    · simp only [he, ↓reduceIte, mul_one, mul_neg_one, Real.cosh_eq]
      ring
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_toricEdge,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, mul_pow]

/-- Exact paramagnetic (`β = 0`) expectation value of `toricLogicalMatchFactor L R`. -/
theorem toricReplicaExpect_zero_toricLogicalMatchFactor (L R : ℕ) [NeZero L] [NeZero R]
    (h : ℝ) :
    toricReplicaExpect L R 0 h (toricLogicalMatchFactor L R) =
      (((1 + Real.tanh h ^ L) / 2) ^ R + ((1 - Real.tanh h ^ L) / 2) ^ R) ^ 2 := by
  have hL1 : 1 ≤ L ^ 2 := by
    have : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    nlinarith
  have hL0 : L ^ 2 ≠ 0 := by omega
  have hH : ∀ η : Fin R → ToricConfig L,
      Real.exp (-toricReplicaH L R 0 h η) =
        ∏ α : Fin R, ∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (η α e)) :=
    fun η ↦ by
      rw [toricReplicaH_def, neg_neg]
      simp only [Real.cosh_zero, Real.log_one, mul_zero, zero_mul, Real.tanh_zero,
        zero_pow hL0, add_zero, Real.exp_sum]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum, Real.exp_sum]
  have hmatch : ∀ η : Fin R → ToricConfig L,
      toricLogicalMatchFactor L R η =
        ∑ s₁ : Bool, ∑ s₂ : Bool, ∏ α : Fin R,
          (((1 + ProbabilityTheory.isingSpin s₁ *
              ProbabilityTheory.isingSpinProd (logicalZLoop1 L) (η α)) / 2) *
            ((1 + ProbabilityTheory.isingSpin s₂ *
              ProbabilityTheory.isingSpinProd (logicalZLoop2 L) (η α)) / 2)) := fun η ↦ by
    have hs1 : (∏ α : Fin R,
        (1 + ProbabilityTheory.isingSpinProd (logicalZLoop1 L) (η α) *
          ProbabilityTheory.isingSpinProd (logicalZLoop1 L) (η (α + 1))) / 2) =
        ∑ s₁ : Bool, ∏ α : Fin R,
          (1 + ProbabilityTheory.isingSpin s₁ *
            ProbabilityTheory.isingSpinProd (logicalZLoop1 L) (η α)) / 2 := by
      rw [prod_one_add_mul_shift_div_two _ fun α ↦ sq_eq_one_iff.mp <| by
        rw [sq, ProbabilityTheory.isingSpinProd_mul_isingSpinProd, symmDiff_self,
          Finset.bot_eq_empty, ProbabilityTheory.isingSpinProd_empty]]
      rw [Fintype.sum_bool, ProbabilityTheory.isingSpin_true, ProbabilityTheory.isingSpin_false]
      congr 1 <;> refine Finset.prod_congr rfl fun α _ ↦ by ring
    have hs2 : (∏ α : Fin R,
        (1 + ProbabilityTheory.isingSpinProd (logicalZLoop2 L) (η α) *
          ProbabilityTheory.isingSpinProd (logicalZLoop2 L) (η (α + 1))) / 2) =
        ∑ s₂ : Bool, ∏ α : Fin R,
          (1 + ProbabilityTheory.isingSpin s₂ *
            ProbabilityTheory.isingSpinProd (logicalZLoop2 L) (η α)) / 2 := by
      rw [prod_one_add_mul_shift_div_two _ fun α ↦ sq_eq_one_iff.mp <| by
        rw [sq, ProbabilityTheory.isingSpinProd_mul_isingSpinProd, symmDiff_self,
          Finset.bot_eq_empty, ProbabilityTheory.isingSpinProd_empty]]
      rw [Fintype.sum_bool, ProbabilityTheory.isingSpin_true, ProbabilityTheory.isingSpin_false]
      congr 1 <;> refine Finset.prod_congr rfl fun α _ ↦ by ring
    rw [toricLogicalMatchFactor_def, Finset.prod_mul_distrib, hs1, hs2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  have hsingle : ∀ s₁ s₂ : Bool,
      (∑ σ : ToricConfig L,
        (∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (σ e))) *
          (((1 + ProbabilityTheory.isingSpin s₁ *
              ProbabilityTheory.isingSpinProd (logicalZLoop1 L) σ) / 2) *
            ((1 + ProbabilityTheory.isingSpin s₂ *
              ProbabilityTheory.isingSpinProd (logicalZLoop2 L) σ) / 2))) =
      (2 * Real.cosh h) ^ (2 * L ^ 2) *
        (((1 + ProbabilityTheory.isingSpin s₁ * Real.tanh h ^ L) / 2) *
          ((1 + ProbabilityTheory.isingSpin s₂ * Real.tanh h ^ L) / 2)) := fun s₁ s₂ ↦ by
    have hdisj : symmDiff (logicalZLoop1 L) (logicalZLoop2 L) =
        logicalZLoop1 L ∪ logicalZLoop2 L := by
      rw [Finset.symmDiff_def,
        (disjoint_logicalZLoop1_logicalZLoop2 L).sdiff_eq_left,
        (disjoint_logicalZLoop1_logicalZLoop2 L).symm.sdiff_eq_left]
    have hexpand : ∀ σ : ToricConfig L,
        (∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (σ e))) *
          (((1 + ProbabilityTheory.isingSpin s₁ *
              ProbabilityTheory.isingSpinProd (logicalZLoop1 L) σ) / 2) *
            ((1 + ProbabilityTheory.isingSpin s₂ *
              ProbabilityTheory.isingSpinProd (logicalZLoop2 L) σ) / 2)) =
        (1 / 4 : ℝ) *
          ((∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (σ e))) *
              ProbabilityTheory.isingSpinProd (∅ : Finset (ToricEdge L)) σ +
            ProbabilityTheory.isingSpin s₁ *
              ((∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (σ e))) *
                ProbabilityTheory.isingSpinProd (logicalZLoop1 L) σ) +
            ProbabilityTheory.isingSpin s₂ *
              ((∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (σ e))) *
                ProbabilityTheory.isingSpinProd (logicalZLoop2 L) σ) +
            ProbabilityTheory.isingSpin s₁ * ProbabilityTheory.isingSpin s₂ *
              ((∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (σ e))) *
                ProbabilityTheory.isingSpinProd (logicalZLoop1 L ∪ logicalZLoop2 L) σ)) :=
      fun σ ↦ by
        have h12 : ProbabilityTheory.isingSpinProd (logicalZLoop1 L) σ *
            ProbabilityTheory.isingSpinProd (logicalZLoop2 L) σ =
            ProbabilityTheory.isingSpinProd (logicalZLoop1 L ∪ logicalZLoop2 L) σ := by
          rw [ProbabilityTheory.isingSpinProd_mul_isingSpinProd, hdisj]
        rw [ProbabilityTheory.isingSpinProd_empty, ← h12]
        ring
    simp_rw [hexpand, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_exp_mul_isingSpinProd, Finset.card_empty, pow_zero, mul_one,
      card_logicalZLoop1, card_logicalZLoop2, card_logicalZLoop1_union_logicalZLoop2]
    rw [pow_mul, mul_comm 2 L, pow_mul]
    ring
  rw [toricReplicaExpect_def, toricReplicaZ_zero]
  have hnum : (∑ η : Fin R → ToricConfig L,
      Real.exp (-toricReplicaH L R 0 h η) * toricLogicalMatchFactor L R η) =
      (2 * Real.cosh h) ^ (2 * L ^ 2 * R) *
        (((1 + Real.tanh h ^ L) / 2) ^ R + ((1 - Real.tanh h ^ L) / 2) ^ R) ^ 2 := by
    simp_rw [hH, hmatch, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ s₁ : Bool,
        (∑ η : Fin R → ToricConfig L, ∑ s₂ : Bool,
          (∏ α : Fin R, ∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (η α e))) *
            ∏ α : Fin R,
              (((1 + ProbabilityTheory.isingSpin s₁ *
                  ProbabilityTheory.isingSpinProd (logicalZLoop1 L) (η α)) / 2) *
                ((1 + ProbabilityTheory.isingSpin s₂ *
                  ProbabilityTheory.isingSpinProd (logicalZLoop2 L) (η α)) / 2))) =
        ∑ s₂ : Bool,
          ((2 * Real.cosh h) ^ (2 * L ^ 2) *
            (((1 + ProbabilityTheory.isingSpin s₁ * Real.tanh h ^ L) / 2) *
              ((1 + ProbabilityTheory.isingSpin s₂ * Real.tanh h ^ L) / 2))) ^ R := fun s₁ ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      simp_rw [← Finset.prod_mul_distrib]
      rw [(Fintype.prod_sum fun _ (σ : ToricConfig L) ↦
        (∏ e : ToricEdge L, Real.exp (h * ProbabilityTheory.isingSpin (σ e))) *
          (((1 + ProbabilityTheory.isingSpin s₁ *
              ProbabilityTheory.isingSpinProd (logicalZLoop1 L) σ) / 2) *
            ((1 + ProbabilityTheory.isingSpin s₂ *
              ProbabilityTheory.isingSpinProd (logicalZLoop2 L) σ) / 2))).symm]
      simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hinner, mul_pow, ← pow_mul, ← Finset.mul_sum, Fintype.sum_bool,
      ProbabilityTheory.isingSpin_true, ProbabilityTheory.isingSpin_false, one_mul, neg_one_mul]
    ring
  have hcosh_ne : (2 * Real.cosh h) ^ (2 * L ^ 2 * R) ≠ 0 :=
    pow_ne_zero _ (mul_pos (by norm_num) (Real.cosh_pos h)).ne'
  rw [hnum, mul_div_cancel_left₀ _ hcosh_ne]

/-- Exact paramagnetic (`β = 0`) Rényi AQEC relative entropy
`S^(R)(Λ + B ‖ Λ)` for `2 ≤ L`, `2 ≤ R`, `0 < p < 1` (repaired SI Eq. S90). -/
theorem toricRenyiAqecRelEnt_zero (L R : ℕ) (hL : 2 ≤ L) (hR : 2 ≤ R) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    toricRenyiAqecRelEnt L R hL 0 p hp0.le hp1.le =
      (2 / (1 - (R : ℝ))) *
        Real.log (((1 + Real.tanh (toricReplicaField p) ^ L) / 2) ^ R +
          ((1 - Real.tanh (toricReplicaField p) ^ L) / 2) ^ R) := by
  let _ : NeZero L := ⟨by omega⟩
  let _ : NeZero R := ⟨by omega⟩
  have hL_ne : L ≠ 0 := by omega
  have ht_lt : |Real.tanh (toricReplicaField p) ^ L| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) (abs_tanh_lt_one _) hL_ne
  have hpos_base :
      0 < ((1 + Real.tanh (toricReplicaField p) ^ L) / 2) ^ R +
        ((1 - Real.tanh (toricReplicaField p) ^ L) / 2) ^ R := by
    have h1 : 0 < (1 + Real.tanh (toricReplicaField p) ^ L) / 2 := by
      linarith [(abs_lt.mp ht_lt).1]
    have h2 : 0 < (1 - Real.tanh (toricReplicaField p) ^ L) / 2 := by
      linarith [(abs_lt.mp ht_lt).2]
    positivity
  rw [toricRenyiAqecRelEnt_eq_log_expect L R hL 0 p hp0 hp1,
    toricReplicaExpect_zero_toricLogicalMatchFactor, sq,
    Real.log_mul hpos_base.ne' hpos_base.ne', ← two_mul]
  ring

/-- Thermodynamic `L → ∞` paramagnetic (`β = 0`) limit `2 log 2` of the Rényi AQEC relative
entropy for all `2 ≤ R` and `0 < p < 1` (SI Eq. S91). -/
theorem tendsto_toricRenyiAqecRelEnt_zero_atTop (R : ℕ) (hR : 2 ≤ R) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto
      (fun L ↦ if hL : 2 ≤ L then toricRenyiAqecRelEnt L R hL 0 p hp0.le hp1.le else 0)
      Filter.atTop (nhds (2 * Real.log 2)) := by
  have htanh : Filter.Tendsto (fun L : ℕ ↦ Real.tanh (toricReplicaField p) ^ L)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_tanh_lt_one _)
  have hbase : Filter.Tendsto
      (fun L : ℕ ↦ ((1 + Real.tanh (toricReplicaField p) ^ L) / 2) ^ R +
        ((1 - Real.tanh (toricReplicaField p) ^ L) / 2) ^ R)
      Filter.atTop (nhds (((1 + 0) / 2 : ℝ) ^ R + ((1 - 0) / 2 : ℝ) ^ R)) :=
    ((((tendsto_const_nhds.add htanh).div_const 2).pow R).add
      (((tendsto_const_nhds.sub htanh).div_const 2).pow R))
  have hlim_pos : (0 : ℝ) < ((1 + 0) / 2 : ℝ) ^ R + ((1 - 0) / 2 : ℝ) ^ R := by positivity
  have hlog : Filter.Tendsto
      (fun L : ℕ ↦ (2 / (1 - (R : ℝ))) *
        Real.log (((1 + Real.tanh (toricReplicaField p) ^ L) / 2) ^ R +
          ((1 - Real.tanh (toricReplicaField p) ^ L) / 2) ^ R))
      Filter.atTop
      (nhds ((2 / (1 - (R : ℝ))) * Real.log (((1 + 0) / 2 : ℝ) ^ R + ((1 - 0) / 2 : ℝ) ^ R))) :=
    (hbase.log hlim_pos.ne').const_mul _
  have hR_ne : 1 - (R : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have hval : (2 / (1 - (R : ℝ))) * Real.log (((1 + 0) / 2 : ℝ) ^ R + ((1 - 0) / 2 : ℝ) ^ R) =
      2 * Real.log 2 := by
    have hsum : ((1 + 0) / 2 : ℝ) ^ R + ((1 - 0) / 2 : ℝ) ^ R = 2 * ((2 : ℝ)⁻¹) ^ R := by ring
    rw [hsum, Real.log_mul (by norm_num) (pow_ne_zero _ (by norm_num)),
      Real.log_pow, Real.log_inv]
    field_simp [hR_ne]
    ring
  rw [hval] at hlog
  refine hlog.congr' (Filter.eventually_atTop.mpr ⟨2, fun L hL ↦ ?_⟩)
  simp only [hL, ↓reduceDIte]
  rw [toricRenyiAqecRelEnt_zero L R hL hR p hp0 hp1]

/-- Counterexample refuting SI Eq. (S89) `Z(0, h) = 2ⁿ coshⁿ h` (missing replica factor `R` in the
exponent): at `L = 2, R = 2, h = 0`, the true value is `2¹⁶` whereas SI Eq. (S89) gives `2⁸`. -/
theorem counterexample_si_eq_S89 :
    toricReplicaZ 2 2 0 0 = (2 : ℝ) ^ 16 ∧
      (2 : ℝ) ^ (2 * 2 ^ 2) * Real.cosh (0 : ℝ) ^ (2 * 2 ^ 2) = (2 : ℝ) ^ 8 ∧
      toricReplicaZ 2 2 0 0 ≠ (2 : ℝ) ^ (2 * 2 ^ 2) * Real.cosh (0 : ℝ) ^ (2 * 2 ^ 2) := by
  rw [toricReplicaZ_zero]
  norm_num

/-- Counterexample refuting SI Eq. (S90) (missing `(1 - R)⁻¹ log(...)` prefactor): at
`L = 2, R = 2, p = 1/2`, `toricRenyiAqecRelEnt = 2 log 2` whereas SI Eq. (S90) gives `1 / 4`. -/
theorem counterexample_si_eq_S90 :
    toricRenyiAqecRelEnt 2 2 (by norm_num) 0 (1 / 2) (by norm_num) (by norm_num) =
        2 * Real.log 2 ∧
      (((1 + Real.tanh (toricReplicaField (1 / 2)) ^ 2) / 2) ^ 2 +
        ((1 - Real.tanh (toricReplicaField (1 / 2)) ^ 2) / 2) ^ 2) ^ 2 = (1 / 4 : ℝ) ∧
      toricRenyiAqecRelEnt 2 2 (by norm_num) 0 (1 / 2) (by norm_num) (by norm_num) ≠
        (((1 + Real.tanh (toricReplicaField (1 / 2)) ^ 2) / 2) ^ 2 +
          ((1 - Real.tanh (toricReplicaField (1 / 2)) ^ 2) / 2) ^ 2) ^ 2 := by
  have hval :
      toricRenyiAqecRelEnt 2 2 (by norm_num) 0 (1 / 2) (by norm_num) (by norm_num) =
        2 * Real.log 2 := by
    rw [toricRenyiAqecRelEnt_zero 2 2 (by norm_num) (by norm_num) (1 / 2)
        (by norm_num) (by norm_num),
      toricReplicaField_half, Real.tanh_zero]
    norm_num
    rw [one_div, Real.log_inv]
    ring
  have hbad :
      (((1 + Real.tanh (toricReplicaField (1 / 2)) ^ 2) / 2) ^ 2 +
        ((1 - Real.tanh (toricReplicaField (1 / 2)) ^ 2) / 2) ^ 2) ^ 2 = (1 / 4 : ℝ) := by
    rw [toricReplicaField_half, Real.tanh_zero]
    norm_num
  refine ⟨hval, hbad, ?_⟩
  rw [hval, hbad]
  linarith [Real.log_two_gt_d9]

/-- Zero-field (`h = 0`, `p = 1/2`) pure plaquette-coupled 1D replica Ising Hamiltonian
(SI Eq. S92). -/
theorem toricReplicaH_field_zero (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ)
    (η : Fin R → ToricConfig L) :
    toricReplicaH L R β 0 η =
      -(∑ α : Fin R,
        ((1 / 2 : ℝ) * Real.log (Real.cosh β) *
          ∑ p : ToricSite L, plaquetteSpin (η α) p * plaquetteSpin (η (α + 1)) p +
        Real.log (1 + Real.tanh β ^ (L ^ 2) *
          if (∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p)
          then 1 else 0))) := by
  simp [toricReplicaH_def]

end Papers.arxiv_2312_16991
