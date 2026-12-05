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

public import Papers.arxiv_2312_16991.ToricReplica

import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Toric Code Replica Matrix Traces and Rényi AQEC Relative Entropy

Formalizes the exact integer replica trace formulas `Tr((Λ + B)^R)` and `Tr(Λ^R)` for the
imperfectly POVM-prepared 2D toric code under single-qubit bit-flip noise (`2 ≤ L`, `1 ≤ R`,
`0 < p < 1`), defines the Rényi AQEC relative entropy `toricRenyiAqecRelEnt`, and proves its
exact representation `(1 - R)⁻¹ log ⟨toricLogicalMatchFactor⟩` as a classical statistical-mechanical
expectation value (`2 ≤ R`). Asymptotic limits (`β → +∞`, `β = 0`, `h = 0`) are formalized
downstream in `ToricReplicaLimits`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16991.trace_toricImperfectQEC_aqecTotalMatrix_pow`,
  `Papers.arxiv_2312_16991.trace_toricImperfectQEC_aqecLambdaMatrix_pow`: exact integer replica
  trace formulas in terms of `toricReplicaZ` and `toricLogicalMatchFactor` (SI Eqs. S82, S84).
- `Papers.arxiv_2312_16991.toricRenyiAqecRelEnt`,
  `Papers.arxiv_2312_16991.toricRenyiAqecRelEnt_eq_log_expect`: Rényi AQEC relative entropy and
  its classical replica expectation representation (Main Text Eq. 14, SI Eq. S85).

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Main Text Eq. (14) and
Supplemental Information Sec. SIII, Eqs. (S82), (S84)–(S85).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Exact Replica Trace Identities and Rényi AQEC Relative Entropy -/

private lemma finRotate_eq_add_one {R : ℕ} [NeZero R] (α : Fin R) :
    finRotate R α = α + 1 := by
  have h := finRotate_apply α
  convert h using 1

private lemma prod_sqrt_mul_shift {R : ℕ} [NeZero R] (f : Fin R → ℝ)
    (hf : ∀ α, 0 ≤ f α) :
    (∏ α : Fin R, Real.sqrt (f α * f (α + 1))) = ∏ α : Fin R, f α := by
  have h1 : (∏ α : Fin R, Real.sqrt (f α * f (α + 1))) =
      (∏ α : Fin R, Real.sqrt (f α)) * (∏ α : Fin R, Real.sqrt (f (α + 1))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun α _ ↦ Real.sqrt_mul (hf α) _
  have hshift : (∏ α : Fin R, Real.sqrt (f (α + 1))) = ∏ α : Fin R, Real.sqrt (f α) := by
    simp_rw [← finRotate_eq_add_one]
    exact Equiv.prod_comp (finRotate R) (fun α ↦ Real.sqrt (f α))
  rw [h1, hshift, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ ↦ Real.mul_self_sqrt (hf α)

private lemma prod_commSign_symmDiff_shift {L R : ℕ} [NeZero L] [NeZero R]
    (c : Fin R → Finset (ToricEdge L)) (q₀ : Bool × Bool) :
    (∏ α : Fin R, commSign (symmDiff (c α) (c (α + 1))) q₀) = 1 := by
  simp_rw [commSign_symmDiff, Finset.prod_mul_distrib]
  have hshift : (∏ α : Fin R, commSign (c (α + 1)) q₀) = ∏ α : Fin R, commSign (c α) q₀ := by
    simp_rw [← finRotate_eq_add_one]
    exact Equiv.prod_comp (finRotate R) (fun α ↦ commSign (c α) q₀)
  rw [hshift, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun α _ ↦ ?_
  rw [commSign_def, ← pow_add, ← two_mul]
  exact (even_two_mul _).neg_one_pow

private lemma prod_eq_shift_sum_const {R : ℕ} [NeZero R] {α : Type*} [Fintype α] [DecidableEq α]
    (g : (Fin R → α) → ℝ) :
    (∑ q : Fin R → α, (∏ i : Fin R, if q i = q (i + 1) then (1 : ℝ) else 0) * g q) =
      ∑ a : α, g (fun _ ↦ a) := by
  classical
  have hconst_iff : ∀ q : Fin R → α,
      (∀ i : Fin R, q i = q (i + 1)) ↔ ∃ a : α, q = fun _ ↦ a := fun q ↦ by
    refine ⟨fun h ↦ ⟨q 0, funext fun ⟨k, hk⟩ ↦ ?_⟩, fun ⟨a, ha⟩ i ↦ by simp [ha]⟩
    induction k with
    | zero => rfl
    | succ m ih =>
      have hm : m < R := Nat.lt_of_succ_lt hk
      have hstep := h ⟨m, hm⟩
      have hsucc : (⟨m, hm⟩ : Fin R) + 1 = ⟨m + 1, hk⟩ := by
        ext; simp [Fin.add_def, Nat.mod_eq_of_lt hk]
      rw [hsucc] at hstep
      exact hstep.symm.trans (ih hm)
  have hprod : ∀ q : Fin R → α,
      (∏ i : Fin R, if q i = q (i + 1) then (1 : ℝ) else 0) =
        if ∃ a : α, q = fun _ ↦ a then 1 else 0 := fun q ↦ by
    by_cases h : ∀ i : Fin R, q i = q (i + 1)
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ((hconst_iff q).mp h)).elim]
      exact Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot (h i)).elim
    · rw [ite_eq_right_iff.mpr fun hex ↦ (h ((hconst_iff q).mpr hex)).elim]
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (ite_eq_right_iff.mpr fun heq ↦ (hi₀ heq).elim)
  simp_rw [hprod]
  let S := (Finset.univ : Finset α).image (fun (a : α) (_ : Fin R) ↦ a)
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦ congrFun h 0)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot ⟨a, rfl⟩).elim), one_mul]
  · intro q _ hq
    have hnot : ¬ ∃ a : α, q = fun _ ↦ a := by
      rintro ⟨a, rfl⟩
      exact hq (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    simp [hnot]

private lemma prod_replica_weight_cOfSpin (L R : ℕ) [NeZero L] [NeZero R] (hL : 2 ≤ L)
    (β : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (η : Fin R → ToricConfig L) :
    (∏ α : Fin R,
      (1 / 4 : ℝ) * Real.sqrt (toricBitFlipProb L p (cOfSpin (η α)) *
        toricBitFlipProb L p (cOfSpin (η (α + 1)))) *
      ((Real.cosh β ^ (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹ *
        ((1 + Real.tanh β ^ (L ^ 2) *
          (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
            then 1 else 0)) /
          (1 + Real.tanh β ^ (L ^ 2))))) =
    ((4 : ℝ) ^ R * (2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R) *
      Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) * (1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹ *
      Real.exp (-toricReplicaH L R β (toricReplicaField p) η) := by
  have hL1 : 1 ≤ L ^ 2 := by nlinarith
  have hc2_ne : Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) ≠ 0 :=
    pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (Real.cosh_pos β))
  have ht_ne : (1 + Real.tanh β ^ (L ^ 2)) ^ R ≠ 0 :=
    pow_ne_zero _ (one_add_tanh_pow_pos hL1 β).ne'
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h4 : (∏ _ : Fin R, (1 / 4 : ℝ)) = ((4 : ℝ) ^ R)⁻¹ := by
    simp [Finset.card_univ, Fintype.card_fin]
  have hp_prod : (∏ α : Fin R,
      Real.sqrt (toricBitFlipProb L p (cOfSpin (η α)) *
        toricBitFlipProb L p (cOfSpin (η (α + 1))))) =
      ((2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R))⁻¹ *
        ∏ α : Fin R, Real.exp (toricReplicaField p *
          ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) := by
    rw [prod_sqrt_mul_shift _ fun α ↦ toricBitFlipProb_nonneg hp0.le hp1.le _]
    simp_rw [toricBitFlipProb_cOfSpin L hp0 hp1, div_eq_mul_inv, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow, ← pow_mul]
    ring
  rw [h4, hp_prod, exp_neg_toricReplicaH_eq]
  simp_rw [Finset.prod_mul_distrib]
  set Pexp := ∏ α : Fin R, Real.exp (toricReplicaField p *
    ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e))
  set Pcosh := ∏ α : Fin R,
    (Real.cosh β ^ (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹
  set Pratio := ∏ α : Fin R,
    ((1 + Real.tanh β ^ (L ^ 2) *
      (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1))) then 1 else 0)) /
      (1 + Real.tanh β ^ (L ^ 2)))
  set c4 := (4 : ℝ) ^ R
  set ch := (2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R)
  set cs := Real.sqrt (Real.cosh β) ^ (L ^ 2 * R)
  set ct := (1 + Real.tanh β ^ (L ^ 2)) ^ R
  have hcancel : (c4 * ch * cs * ct)⁻¹ * (cs * ct * (Pexp * Pcosh * Pratio)) =
      (c4⁻¹ * (ch⁻¹ * Pexp)) * (Pcosh * Pratio) := by
    simp only [mul_inv]
    have hs : cs⁻¹ * cs = 1 := inv_mul_cancel₀ hc2_ne
    have ht : ct⁻¹ * ct = 1 := inv_mul_cancel₀ ht_ne
    calc (c4⁻¹ * ch⁻¹ * cs⁻¹ * ct⁻¹) * (cs * ct * (Pexp * Pcosh * Pratio))
        = (c4⁻¹ * (ch⁻¹ * Pexp)) * (Pcosh * Pratio) * ((cs⁻¹ * cs) * (ct⁻¹ * ct)) := by ring
      _ = (c4⁻¹ * (ch⁻¹ * Pexp)) * (Pcosh * Pratio) := by rw [hs, ht, mul_one, mul_one]
  exact hcancel.symm

private lemma prod_complex_eq_ofReal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, ((f i : ℝ) : ℂ)) = ((∏ i ∈ s, f i : ℝ) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul]

/-- Exact replica trace identity for `(Λ + B) ^ R` in terms of `toricReplicaZ`
(SI Eq. S82). -/
theorem trace_toricImperfectQEC_aqecTotalMatrix_pow (L R : ℕ) [NeZero L] [NeZero R]
    (hL : 2 ≤ L) (β p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ((toricImperfectQEC L hL β p hp0.le hp1.le).aqecTotalMatrix ^ R).trace =
      ((((((4 : ℝ) ^ (R - 1) *
        (2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R) *
        Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) *
        (1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹ *
        toricReplicaZ L R β (toricReplicaField p)) : ℝ) : ℂ)) := by
  have hR_ne : R ≠ 0 := NeZero.ne R
  have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR_ne
  rw [Matrix.trace_pow_eq_sum_prod _ hR_ne]
  let eProd : ((Fin R → Finset (ToricEdge L)) × (Fin R → Bool × Bool)) ≃
      (Fin R → Finset (ToricEdge L) × Bool × Bool) :=
    { toFun := fun p α ↦ (p.1 α, p.2 α)
      invFun := fun w ↦ (fun α ↦ (w α).1, fun α ↦ (w α).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp eProd, Fintype.sum_prod_type]
  simp only [eProd, Equiv.coe_fn_mk]
  have hterm : ∀ (c : Fin R → Finset (ToricEdge L)) (q : Fin R → Bool × Bool),
      (∏ α : Fin R, (toricImperfectQEC L hL β p hp0.le hp1.le).aqecTotalMatrix
        (c α, q α) (c (finRotate R α), q (finRotate R α))) =
      (((∏ α : Fin R, if q α = q (α + 1) then (1 : ℝ) else 0) *
        (∏ α : Fin R, (1 / 4 : ℝ) *
          Real.sqrt (toricBitFlipProb L p (c α) * toricBitFlipProb L p (c (α + 1))) *
          commSign (symmDiff (c α) (c (α + 1))) (q (α + 1)) *
          ((Real.cosh β ^ (coboundary (symmDiff (c α) (c (α + 1)))).card)⁻¹ *
            ((1 + Real.tanh β ^ (L ^ 2) *
              (if coboundary (c α) = coboundary (c (α + 1)) then 1 else 0)) /
              (1 + Real.tanh β ^ (L ^ 2))))) : ℝ) : ℂ) := fun c q ↦ by
    have hfac : ∀ α : Fin R,
        (toricImperfectQEC L hL β p hp0.le hp1.le).aqecTotalMatrix
          (c α, q α) (c (finRotate R α), q (finRotate R α)) =
        ((((if q α = q (α + 1) then (1 : ℝ) else 0) *
          ((1 / 4 : ℝ) *
            Real.sqrt (toricBitFlipProb L p (c α) * toricBitFlipProb L p (c (α + 1))) *
            commSign (symmDiff (c α) (c (α + 1))) (q (α + 1)) *
            ((Real.cosh β ^ (coboundary (symmDiff (c α) (c (α + 1)))).card)⁻¹ *
              ((1 + Real.tanh β ^ (L ^ 2) *
                (if coboundary (c α) = coboundary (c (α + 1)) then 1 else 0)) /
                (1 + Real.tanh β ^ (L ^ 2)))))) : ℝ) : ℂ) := fun α ↦ by
      rw [finRotate_eq_add_one, toricImperfectQEC_aqecTotalMatrix_apply]
      by_cases hq : q α = q (α + 1)
      · simp only [hq, ↓reduceIte, one_mul]
        push_cast; ring
      · simp [hq]
    simp_rw [hfac, prod_complex_eq_ofReal, Finset.prod_mul_distrib]
  simp_rw [hterm, ← Complex.ofReal_sum]
  congr 1
  have hinner : ∀ c : Fin R → Finset (ToricEdge L),
      (∑ q : Fin R → Bool × Bool,
        (∏ α : Fin R, if q α = q (α + 1) then (1 : ℝ) else 0) *
          ∏ α : Fin R,
            (1 / 4 : ℝ) *
              Real.sqrt (toricBitFlipProb L p (c α) * toricBitFlipProb L p (c (α + 1))) *
              commSign (symmDiff (c α) (c (α + 1))) (q (α + 1)) *
              ((Real.cosh β ^ (coboundary (symmDiff (c α) (c (α + 1)))).card)⁻¹ *
                ((1 + Real.tanh β ^ (L ^ 2) *
                  (if coboundary (c α) = coboundary (c (α + 1)) then 1 else 0)) /
                  (1 + Real.tanh β ^ (L ^ 2))))) =
      4 * ∏ α : Fin R,
        (1 / 4 : ℝ) *
          Real.sqrt (toricBitFlipProb L p (c α) * toricBitFlipProb L p (c (α + 1))) *
          ((Real.cosh β ^ (coboundary (symmDiff (c α) (c (α + 1)))).card)⁻¹ *
            ((1 + Real.tanh β ^ (L ^ 2) *
              (if coboundary (c α) = coboundary (c (α + 1)) then 1 else 0)) /
              (1 + Real.tanh β ^ (L ^ 2)))) := fun c ↦ by
    rw [prod_eq_shift_sum_const]
    have hq0 : ∀ q₀ : Bool × Bool,
        (∏ α : Fin R,
          (1 / 4 : ℝ) *
            Real.sqrt (toricBitFlipProb L p (c α) * toricBitFlipProb L p (c (α + 1))) *
            commSign (symmDiff (c α) (c (α + 1))) q₀ *
            ((Real.cosh β ^ (coboundary (symmDiff (c α) (c (α + 1)))).card)⁻¹ *
              ((1 + Real.tanh β ^ (L ^ 2) *
                (if coboundary (c α) = coboundary (c (α + 1)) then 1 else 0)) /
                (1 + Real.tanh β ^ (L ^ 2))))) =
        ∏ α : Fin R,
          (1 / 4 : ℝ) *
            Real.sqrt (toricBitFlipProb L p (c α) * toricBitFlipProb L p (c (α + 1))) *
            ((Real.cosh β ^ (coboundary (symmDiff (c α) (c (α + 1)))).card)⁻¹ *
              ((1 + Real.tanh β ^ (L ^ 2) *
                (if coboundary (c α) = coboundary (c (α + 1)) then 1 else 0)) /
                (1 + Real.tanh β ^ (L ^ 2)))) := fun q₀ ↦ by
      have hre : ∀ α : Fin R,
          (1 / 4 : ℝ) *
            Real.sqrt (toricBitFlipProb L p (c α) * toricBitFlipProb L p (c (α + 1))) *
            commSign (symmDiff (c α) (c (α + 1))) q₀ *
            ((Real.cosh β ^ (coboundary (symmDiff (c α) (c (α + 1)))).card)⁻¹ *
              ((1 + Real.tanh β ^ (L ^ 2) *
                (if coboundary (c α) = coboundary (c (α + 1)) then 1 else 0)) /
                (1 + Real.tanh β ^ (L ^ 2)))) =
          commSign (symmDiff (c α) (c (α + 1))) q₀ *
            ((1 / 4 : ℝ) *
              Real.sqrt (toricBitFlipProb L p (c α) * toricBitFlipProb L p (c (α + 1))) *
              ((Real.cosh β ^ (coboundary (symmDiff (c α) (c (α + 1)))).card)⁻¹ *
                ((1 + Real.tanh β ^ (L ^ 2) *
                  (if coboundary (c α) = coboundary (c (α + 1)) then 1 else 0)) /
                  (1 + Real.tanh β ^ (L ^ 2))))) := fun _ ↦ by ring
      simp_rw [hre, Finset.prod_mul_distrib, prod_commSign_symmDiff_shift, one_mul]
    simp_rw [hq0, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul]
    norm_num
  rw [Finset.sum_congr rfl fun c _ ↦ hinner c]
  let eSpin : (Fin R → ToricConfig L) ≃ (Fin R → Finset (ToricEdge L)) :=
    Equiv.piCongrRight fun _ ↦ toricSpinEquiv L
  rw [← Equiv.sum_comp eSpin]
  have hspin : ∀ η : Fin R → ToricConfig L,
      (4 * ∏ α : Fin R,
        (1 / 4 : ℝ) *
          Real.sqrt (toricBitFlipProb L p (eSpin η α) * toricBitFlipProb L p (eSpin η (α + 1))) *
          ((Real.cosh β ^ (coboundary (symmDiff (eSpin η α) (eSpin η (α + 1)))).card)⁻¹ *
            ((1 + Real.tanh β ^ (L ^ 2) *
              (if coboundary (eSpin η α) = coboundary (eSpin η (α + 1)) then 1 else 0)) /
              (1 + Real.tanh β ^ (L ^ 2))))) =
      ((4 : ℝ) ^ (R - 1) *
        (2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R) *
        Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) *
        (1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹ *
        Real.exp (-toricReplicaH L R β (toricReplicaField p) η) := fun η ↦ by
    have he : ∀ α : Fin R, eSpin η α = cOfSpin (η α) := fun _ ↦ by simp [eSpin]
    simp_rw [he, prod_replica_weight_cOfSpin L R hL β hp0 hp1 η]
    have h4pow : (4 : ℝ) * ((4 : ℝ) ^ R)⁻¹ = ((4 : ℝ) ^ (R - 1))⁻¹ := by
      have hR_eq : (4 : ℝ) ^ R = (4 : ℝ) ^ (R - 1) * 4 := by
        rw [← pow_succ, Nat.sub_add_cancel hR1]
      rw [hR_eq]
      field_simp
    have h4ne : (4 : ℝ) ^ (R - 1) ≠ 0 := by positivity
    rw [← mul_assoc]
    congr 1
    simp only [mul_inv]
    linear_combination
      ((2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R))⁻¹ *
        (Real.sqrt (Real.cosh β) ^ (L ^ 2 * R))⁻¹ * ((1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹ * h4pow
  simp_rw [hspin, ← Finset.mul_sum, toricReplicaZ_def]

/-- Exact replica trace identity for `Λ ^ R` in terms of `toricReplicaZ` and
`toricLogicalMatchFactor` (SI Eq. S84). -/
theorem trace_toricImperfectQEC_aqecLambdaMatrix_pow (L R : ℕ) [NeZero L] [NeZero R]
    (hL : 2 ≤ L) (β p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ((toricImperfectQEC L hL β p hp0.le hp1.le).aqecLambdaMatrix ^ R).trace =
      ((((((4 : ℝ) ^ (R - 1) *
        (2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R) *
        Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) *
        (1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹ *
        (toricReplicaZ L R β (toricReplicaField p) *
          toricReplicaExpect L R β (toricReplicaField p)
            (toricLogicalMatchFactor L R))) : ℝ) : ℂ)) := by
  have hR_ne : R ≠ 0 := NeZero.ne R
  have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR_ne
  rw [Matrix.trace_pow_eq_sum_prod _ hR_ne]
  let eProd : ((Fin R → Finset (ToricEdge L)) × (Fin R → Bool × Bool)) ≃
      (Fin R → Finset (ToricEdge L) × Bool × Bool) :=
    { toFun := fun p α ↦ (p.1 α, p.2 α)
      invFun := fun w ↦ (fun α ↦ (w α).1, fun α ↦ (w α).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp eProd, Fintype.sum_prod_type]
  simp only [eProd, Equiv.coe_fn_mk]
  have hterm : ∀ (c : Fin R → Finset (ToricEdge L)) (q : Fin R → Bool × Bool),
      (∏ α : Fin R, (toricImperfectQEC L hL β p hp0.le hp1.le).aqecLambdaMatrix
        (c α, q α) (c (finRotate R α), q (finRotate R α))) =
      (((∏ α : Fin R, if q α = q (α + 1) then (1 : ℝ) else 0) *
        ((∏ α : Fin R, if logicalClass (c α) = logicalClass (c (α + 1)) then (1 : ℝ) else 0) *
        (∏ α : Fin R, (1 / 4 : ℝ) *
          Real.sqrt (toricBitFlipProb L p (c α) * toricBitFlipProb L p (c (α + 1))) *
          ((Real.cosh β ^ (coboundary (symmDiff (c α) (c (α + 1)))).card)⁻¹ *
            ((1 + Real.tanh β ^ (L ^ 2) *
              (if coboundary (c α) = coboundary (c (α + 1)) then 1 else 0)) /
              (1 + Real.tanh β ^ (L ^ 2)))))) : ℝ) : ℂ) := fun c q ↦ by
    have hfac : ∀ α : Fin R,
        (toricImperfectQEC L hL β p hp0.le hp1.le).aqecLambdaMatrix
          (c α, q α) (c (finRotate R α), q (finRotate R α)) =
        ((((if q α = q (α + 1) then (1 : ℝ) else 0) *
          ((if logicalClass (c α) = logicalClass (c (α + 1)) then (1 : ℝ) else 0) *
          ((1 / 4 : ℝ) *
            Real.sqrt (toricBitFlipProb L p (c α) * toricBitFlipProb L p (c (α + 1))) *
            ((Real.cosh β ^ (coboundary (symmDiff (c α) (c (α + 1)))).card)⁻¹ *
              ((1 + Real.tanh β ^ (L ^ 2) *
                (if coboundary (c α) = coboundary (c (α + 1)) then 1 else 0)) /
                (1 + Real.tanh β ^ (L ^ 2))))))) : ℝ) : ℂ) := fun α ↦ by
      rw [finRotate_eq_add_one, toricImperfectQEC_aqecLambdaMatrix_apply]
      by_cases hl : logicalClass (c α) = logicalClass (c (α + 1)) <;>
        by_cases hq : q α = q (α + 1)
      · simp only [hl, hq, and_self, ↓reduceIte, one_mul]
        push_cast; ring
      · simp [hl, hq]
      · simp [hl, hq]
      · simp [hl, hq]
    simp_rw [hfac, prod_complex_eq_ofReal, Finset.prod_mul_distrib]
  simp_rw [hterm, ← Complex.ofReal_sum]
  congr 1
  have hinner : ∀ c : Fin R → Finset (ToricEdge L),
      (∑ q : Fin R → Bool × Bool,
        (∏ α : Fin R, if q α = q (α + 1) then (1 : ℝ) else 0) *
          ((∏ α : Fin R, if logicalClass (c α) = logicalClass (c (α + 1)) then (1 : ℝ) else 0) *
            ∏ α : Fin R,
              (1 / 4 : ℝ) *
                Real.sqrt (toricBitFlipProb L p (c α) * toricBitFlipProb L p (c (α + 1))) *
                ((Real.cosh β ^ (coboundary (symmDiff (c α) (c (α + 1)))).card)⁻¹ *
                  ((1 + Real.tanh β ^ (L ^ 2) *
                    (if coboundary (c α) = coboundary (c (α + 1)) then 1 else 0)) /
                    (1 + Real.tanh β ^ (L ^ 2)))))) =
      (∏ α : Fin R, if logicalClass (c α) = logicalClass (c (α + 1)) then (1 : ℝ) else 0) *
        (4 * ∏ α : Fin R,
          (1 / 4 : ℝ) *
            Real.sqrt (toricBitFlipProb L p (c α) * toricBitFlipProb L p (c (α + 1))) *
            ((Real.cosh β ^ (coboundary (symmDiff (c α) (c (α + 1)))).card)⁻¹ *
              ((1 + Real.tanh β ^ (L ^ 2) *
                (if coboundary (c α) = coboundary (c (α + 1)) then 1 else 0)) /
                (1 + Real.tanh β ^ (L ^ 2))))) := fun c ↦ by
    rw [prod_eq_shift_sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    norm_num; ring
  rw [Finset.sum_congr rfl fun c _ ↦ hinner c]
  let eSpin : (Fin R → ToricConfig L) ≃ (Fin R → Finset (ToricEdge L)) :=
    Equiv.piCongrRight fun _ ↦ toricSpinEquiv L
  rw [← Equiv.sum_comp eSpin]
  have hspin : ∀ η : Fin R → ToricConfig L,
      (∏ α : Fin R,
        if logicalClass (eSpin η α) = logicalClass (eSpin η (α + 1)) then (1 : ℝ) else 0) *
        (4 * ∏ α : Fin R,
          (1 / 4 : ℝ) *
            Real.sqrt (toricBitFlipProb L p (eSpin η α) * toricBitFlipProb L p (eSpin η (α + 1))) *
            ((Real.cosh β ^ (coboundary (symmDiff (eSpin η α) (eSpin η (α + 1)))).card)⁻¹ *
              ((1 + Real.tanh β ^ (L ^ 2) *
                (if coboundary (eSpin η α) = coboundary (eSpin η (α + 1)) then 1 else 0)) /
                (1 + Real.tanh β ^ (L ^ 2))))) =
      ((4 : ℝ) ^ (R - 1) *
        (2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R) *
        Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) *
        (1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹ *
        (Real.exp (-toricReplicaH L R β (toricReplicaField p) η) *
          toricLogicalMatchFactor L R η) := fun η ↦ by
    have he : ∀ α : Fin R, eSpin η α = cOfSpin (η α) := fun _ ↦ by simp [eSpin]
    have hmatch : (∏ α : Fin R,
        if logicalClass (cOfSpin (η α)) = logicalClass (cOfSpin (η (α + 1)))
        then (1 : ℝ) else 0) = toricLogicalMatchFactor L R η := by
      rw [toricLogicalMatchFactor_eq_ite]
      by_cases h : ∀ α : Fin R,
          logicalClass (cOfSpin (η α)) = logicalClass (cOfSpin (η (α + 1)))
      · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim]
        exact Finset.prod_eq_one fun α _ ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot (h α)).elim
      · rw [ite_eq_right_iff.mpr fun hall ↦ (h hall).elim]
        push Not at h
        obtain ⟨α₀, hα₀⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ α₀)
          (ite_eq_right_iff.mpr fun heq ↦ (hα₀ heq).elim)
    simp_rw [he, hmatch, prod_replica_weight_cOfSpin L R hL β hp0 hp1 η]
    have h4pow : (4 : ℝ) * ((4 : ℝ) ^ R)⁻¹ = ((4 : ℝ) ^ (R - 1))⁻¹ := by
      have hR_eq : (4 : ℝ) ^ R = (4 : ℝ) ^ (R - 1) * 4 := by
        rw [← pow_succ, Nat.sub_add_cancel hR1]
      rw [hR_eq]
      field_simp
    have h4eq : ((4 : ℝ) ^ (R - 1) *
        (2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R) *
        Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) *
        (1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹ =
        (4 * ((4 : ℝ) ^ R)⁻¹) *
          ((2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R) *
            Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) *
            (1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹ := by
      rw [h4pow]; simp only [mul_inv]; ring
    rw [h4eq]
    ring
  simp_rw [hspin, ← Finset.mul_sum, toricReplicaExpect_def]
  rw [mul_div_cancel₀ _ (toricReplicaZ_pos L R β (toricReplicaField p)).ne']

/-- Rényi AQEC relative entropy `S^(R)(Λ + B ‖ Λ) = (R - 1)⁻¹ log(tr((Λ+B)^R) / tr(Λ^R))`
for the imperfectly POVM-prepared 2D toric code under bit-flip noise (Main Text Eq. 14). -/
def toricRenyiAqecRelEnt (L R : ℕ) (hL : 2 ≤ L) (β p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  let _ : NeZero L := ⟨by omega⟩
  ((R : ℝ) - 1)⁻¹ *
    Real.log (RCLike.re ((toricImperfectQEC L hL β p hp0 hp1).aqecTotalMatrix ^ R).trace /
      RCLike.re ((toricImperfectQEC L hL β p hp0 hp1).aqecLambdaMatrix ^ R).trace)

/-- Definitional expansion of `toricRenyiAqecRelEnt`. -/
theorem toricRenyiAqecRelEnt_def (L R : ℕ) [NeZero L] (hL : 2 ≤ L) (β p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    toricRenyiAqecRelEnt L R hL β p hp0 hp1 =
      ((R : ℝ) - 1)⁻¹ *
        Real.log (RCLike.re ((toricImperfectQEC L hL β p hp0 hp1).aqecTotalMatrix ^ R).trace /
          RCLike.re ((toricImperfectQEC L hL β p hp0 hp1).aqecLambdaMatrix ^ R).trace) := by rfl

/-- Exact statistical-mechanical expectation formula for the Rényi AQEC relative entropy
`S^(R)(Λ + B ‖ Λ) = (1 - R)⁻¹ log ⟨toricLogicalMatchFactor⟩` (Main Text Eq. 14, SI Eq. S85). -/
theorem toricRenyiAqecRelEnt_eq_log_expect (L R : ℕ) [NeZero L] [NeZero R] (hL : 2 ≤ L)
    (β p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    toricRenyiAqecRelEnt L R hL β p hp0.le hp1.le =
      (1 - (R : ℝ))⁻¹ *
        Real.log (toricReplicaExpect L R β (toricReplicaField p)
          (toricLogicalMatchFactor L R)) := by
  have hL1 : 1 ≤ L ^ 2 := by nlinarith
  have hC_pos : 0 < ((4 : ℝ) ^ (R - 1) *
      (2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R) *
      Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) *
      (1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹ := by
    have h4 : 0 < (4 : ℝ) ^ (R - 1) := by positivity
    have hc1 : 0 < (2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R) :=
      pow_pos (mul_pos (by norm_num) (Real.cosh_pos _)) _
    have hc2 : 0 < Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) :=
      pow_pos (Real.sqrt_pos.mpr (Real.cosh_pos β)) _
    have ht : 0 < (1 + Real.tanh β ^ (L ^ 2)) ^ R :=
      pow_pos (one_add_tanh_pow_pos hL1 β) _
    positivity
  have hZ_ne : toricReplicaZ L R β (toricReplicaField p) ≠ 0 :=
    (toricReplicaZ_pos L R β (toricReplicaField p)).ne'
  have hE_pos : 0 < toricReplicaExpect L R β (toricReplicaField p)
      (toricLogicalMatchFactor L R) :=
    toricReplicaExpect_toricLogicalMatchFactor_pos L R β (toricReplicaField p)
  rw [toricRenyiAqecRelEnt_def, trace_toricImperfectQEC_aqecTotalMatrix_pow L R hL β p hp0 hp1,
    trace_toricImperfectQEC_aqecLambdaMatrix_pow L R hL β p hp0 hp1]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  have hdiv : (((4 : ℝ) ^ (R - 1) *
      (2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R) *
      Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) *
      (1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹ * toricReplicaZ L R β (toricReplicaField p)) /
      (((4 : ℝ) ^ (R - 1) *
        (2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2 * R) *
        Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) *
        (1 + Real.tanh β ^ (L ^ 2)) ^ R)⁻¹ *
        (toricReplicaZ L R β (toricReplicaField p) *
          toricReplicaExpect L R β (toricReplicaField p) (toricLogicalMatchFactor L R))) =
      (toricReplicaExpect L R β (toricReplicaField p) (toricLogicalMatchFactor L R))⁻¹ := by
    field_simp [hC_pos.ne', hZ_ne, hE_pos.ne', (pow_pos (one_add_tanh_pow_pos hL1 β) R).ne']
  rw [hdiv, Real.log_inv, show ((R : ℝ) - 1) = -(1 - (R : ℝ)) by ring, inv_neg]
  ring

end Papers.arxiv_2312_16991
