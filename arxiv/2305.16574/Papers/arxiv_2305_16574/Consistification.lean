module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Camillo, Víctor H. Cervantes,
   "Measures of contextuality in cyclic systems and the negative probabilities measure CNT3",
   arXiv:2305.16574 (v1), https://arxiv.org/abs/2305.16574v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16574.LinearPrograms

/-!
# Invariance of the Contextual Fraction under Consistification

State embedding from a rank-$n$ cyclic system $\mathcal{R}_n$ into its rank-$2n$ consistification
$\mathcal{R}_n^\ddagger$, support concentration of feasible defective couplings of
$\mathcal{R}_n^\ddagger$ on embedded states, and invariance
$\mathrm{CNTF}(\mathcal{R}_n^\ddagger) = \mathrm{CNTF}(\mathcal{R}_n)$, formalizing Section 1.2
of Giulio Camillo and Víctor H. Cervantes, *"Measures of contextuality
in cyclic systems and the negative probabilities measure CNT3"* (`arXiv:2305.16574v1`,
`main.tex`) under standard Lean axioms.

## Main declarations

- `embedCyclicState`, `embedCyclicState_injective`: canonical state embedding
  `CyclicState n → CyclicState (2 * n)` duplicating each variable across its two contexts in
  `R.consistify`.
- `isCNTFFeasible_consistify_eq_zero_of_not_range`: every feasible defective coupling `z'` of
  `R.consistify` vanishes outside the range of `embedCyclicState`.
- `cntf_consistify_eq`: `cntf R.consistify = cntf R`.

## Source correspondence

- Section 1.2 (Eq. (25), `main.tex:623-639`): invariance of the
  contextual fraction $\mathrm{CNTF}$ under consistification $\mathcal{R}_n \mapsto
  \mathcal{R}_n^\ddagger$.

## Formalization Notes

None in the consistification invariance identity of Section 1.2.
-/

public section

namespace Papers.arxiv_2305_16574

open scoped BigOperators Matrix

/-- Embed a state `s : CyclicState n` into `CyclicState (2 * n)` by duplicating each variable
across the two contexts of `R.consistify` in which the corresponding content appears. -/
def embedCyclicState {n : ℕ} (s : CyclicState n) : CyclicState (2 * n) :=
  fun ⟨j, side⟩ ↦
    if Even j.val then
      s ((j.val / 2 : ℕ), side)
    else
      let k : ZMod n := (j.val / 2 : ℕ)
      if side then s (k + 1, false) else s (k, true)

lemma embedCyclicState_injective {n : ℕ} [NeZero n] :
    Function.Injective (embedCyclicState (n := n)) := by
  intro s₁ s₂ h
  funext ⟨k, side⟩
  have hk_lt : k.val < n := ZMod.val_lt k
  have h2k_lt : 2 * k.val < 2 * n := by omega
  have h2k_val : ((2 * k.val : ℕ) : ZMod (2 * n)).val = 2 * k.val :=
    ZMod.val_cast_of_lt h2k_lt
  have h2k_even : Even (((2 * k.val : ℕ) : ZMod (2 * n)).val) := by
    rw [h2k_val]; exact even_two_mul k.val
  have h2k_div : ((((2 * k.val : ℕ) : ZMod (2 * n)).val / 2 : ℕ) : ZMod n) = k := by
    rw [h2k_val, Nat.mul_div_right _ Nat.two_pos, ZMod.natCast_zmod_val]
  have heq := congrFun h (((2 * k.val : ℕ) : ZMod (2 * n)), side)
  simp only [embedCyclicState, h2k_even, h2k_div, ↓reduceIte] at heq
  exact heq

lemma isCNTFFeasible_consistify_eq_zero_of_not_range {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {z' : CyclicState (2 * n) → ℝ} (hz' : IsCNTFFeasible R.consistify z')
    {t : CyclicState (2 * n)} (ht : t ∉ Set.range embedCyclicState) :
    z' t = 0 := by
  have hcc := (CyclicSystem.isConsistentlyConnected_iff _).mp R.isConsistentlyConnected_consistify
  rw [isCNTFFeasible_iff, mem_quasiCouplingPyramid_iff] at hz'
  by_contra hne
  have hpos : 0 < z' t := lt_of_le_of_ne (hz'.2 t) (Ne.symm hne)
  have hconn_eq : ∀ j : ZMod (2 * n), t (j, false) = t (j - 1, true) := by
    intro j
    by_contra hdiff
    have hzero_conn :
        R.consistify.fullProbVec (FullRow.conn j (t (j, false)) (t (j - 1, true))) = 0 := by
      simp only [CyclicSystem.fullProbVec_conn, CyclicSystem.connectionCoupling_apply,
        ENNReal.toReal_eq_zero_iff, ENNReal.ofReal_eq_zero]
      left
      have hmarg : R.consistify.fstMarginal j = R.consistify.sndMarginal (j - 1) := hcc j
      rw [hmarg]
      cases hb1 : t (j, false) <;> cases hb2 : t (j - 1, true)
      · exact False.elim (hdiff (hb1.trans hb2.symm))
      · simp
      · simp
      · exact False.elim (hdiff (hb1.trans hb2.symm))
    have hrow_le := hz'.1.1 (FullRow.conn j (t (j, false)) (t (j - 1, true)))
    rw [hzero_conn] at hrow_le
    have hterm_le : z' t ≤ (fullIncidenceMatrix (2 * n) *ᵥ z')
        (FullRow.conn j (t (j, false)) (t (j - 1, true))) := by
      let r0 := FullRow.conn j (t (j, false)) (t (j - 1, true))
      have ht1 : fullIncidenceMatrix (2 * n) r0 t * z' t = z' t := by
        simp [r0]
      have hle := Finset.single_le_sum
        (f := fun u ↦ fullIncidenceMatrix (2 * n) r0 u * z' u)
        (fun u _ ↦ mul_nonneg
          (by simp only [fullIncidenceMatrix_apply]; split_ifs <;> norm_num) (hz'.2 u))
        (Finset.mem_univ t)
      rw [ht1] at hle
      exact hle
    linarith
  refine ht ⟨fun ⟨k, side⟩ ↦ t (((2 * k.val : ℕ) : ZMod (2 * n)), side), ?_⟩
  funext ⟨j, side⟩
  simp only [embedCyclicState]
  by_cases hj : Even j.val
  · simp only [hj, ↓reduceIte]
    have hj_eq : (((2 * (((j.val / 2 : ℕ) : ZMod n)).val : ℕ) : ZMod (2 * n))) = j := by
      have hk_lt : (j.val / 2 : ℕ) < n := by
        have := ZMod.val_lt j; omega
      rw [ZMod.val_natCast_of_lt hk_lt]
      have h2_eq : 2 * (j.val / 2) = j.val := Nat.two_mul_div_two_of_even hj
      rw [h2_eq, ZMod.natCast_zmod_val]
    rw [hj_eq]
  · simp only [hj, ↓reduceIte]
    have hjm1_even : Even (j - 1).val := by
      by_contra hno
      have h1 := (even_zmod_two_mul_add_one (j - 1)).mpr hno
      rw [sub_add_cancel] at h1
      exact hj h1
    have hjm1_div : ((((j - 1).val / 2 : ℕ) : ZMod n)) = ((j.val / 2 : ℕ) : ZMod n) := by
      have h := div_two_zmod_two_mul_add_one_of_even (j - 1) hjm1_even
      rw [sub_add_cancel] at h
      exact h.symm
    have hjm1_eq : (((2 * (((j.val / 2 : ℕ) : ZMod n)).val : ℕ) : ZMod (2 * n))) = j - 1 := by
      rw [← hjm1_div]
      have hk_lt : ((j - 1).val / 2 : ℕ) < n := by
        have := ZMod.val_lt (j - 1); omega
      rw [ZMod.val_natCast_of_lt hk_lt]
      have h2_eq : 2 * ((j - 1).val / 2) = (j - 1).val :=
        Nat.two_mul_div_two_of_even hjm1_even
      rw [h2_eq, ZMod.natCast_zmod_val]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, hjm1_eq]
      exact (hconn_eq j).symm
    · simp only [↓reduceIte]
      have hjp1_even : Even (j + 1).val := (even_zmod_two_mul_add_one j).mpr hj
      have hjp1_div := div_two_zmod_two_mul_add_one_of_odd j hj
      have hjp1_eq :
          (((2 * ((((j.val / 2 : ℕ) : ZMod n) + 1)).val : ℕ) : ZMod (2 * n))) = j + 1 := by
        rw [← hjp1_div]
        have hk_lt : ((j + 1).val / 2 : ℕ) < n := by
          have := ZMod.val_lt (j + 1); omega
        rw [ZMod.val_natCast_of_lt hk_lt]
        have h2_eq : 2 * ((j + 1).val / 2) = (j + 1).val :=
          Nat.two_mul_div_two_of_even hjp1_even
        rw [h2_eq, ZMod.natCast_zmod_val]
      rw [hjp1_eq]
      have hc := hconn_eq (j + 1)
      rw [add_sub_cancel_right] at hc
      exact hc

lemma fullProbVec_conn_diag_of_isConsistentlyConnected {m : ℕ} [NeZero m]
    {S : CyclicSystem m} (hcc : S.IsConsistentlyConnected) (j : ZMod m) (a : Bool) :
    S.fullProbVec (FullRow.conn j a a) = S.fullProbVec (FullRow.margin j false a) := by
  rw [CyclicSystem.isConsistentlyConnected_iff] at hcc
  simp only [CyclicSystem.fullProbVec_conn, CyclicSystem.fullProbVec_margin_false,
    CyclicSystem.connectionCoupling_def]
  rw [hcc j, multimaximalCoupling_self, PMF.map_apply]
  congr 1
  rw [tsum_eq_single a (fun b hb ↦ by simp [hb.symm])]
  simp

/-- Invariance of the contextual fraction `\mathrm{CNTF}` under consistification:
`\mathrm{CNTF}(\mathcal{R}_n^\ddagger) = \mathrm{CNTF}(\mathcal{R}_n)`. -/
theorem cntf_consistify_eq {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    cntf R.consistify = cntf R := by
  simp only [cntf_def]
  congr 1
  apply le_antisymm
  · refine csSup_le ⟨0, ⟨0, IsCNTFFeasible.zero _, by simp⟩⟩ ?_
    rintro _ ⟨z', hz', rfl⟩
    have hz'_def := (isCNTFFeasible_iff _ _).mp hz'
    rw [mem_quasiCouplingPyramid_iff] at hz'_def
    let z : CyclicState n → ℝ := fun s ↦ z' (embedCyclicState s)
    have hsum_eq : ∑ t : CyclicState (2 * n), z' t = ∑ s : CyclicState n, z s := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embedCyclicState))]
      · rw [Finset.sum_image (fun a _ b _ h ↦ embedCyclicState_injective h)]
      · intro t _ ht_not
        rw [Finset.mem_image] at ht_not
        push Not at ht_not
        exact isCNTFFeasible_consistify_eq_zero_of_not_range hz'
          (by rintro ⟨s, hs⟩; exact ht_not s (Finset.mem_univ s) hs)
    have hz : IsCNTFFeasible R z := by
      rw [isCNTFFeasible_iff, mem_quasiCouplingPyramid_iff]
      refine ⟨⟨fun r ↦ ?_, ?_⟩, fun s ↦ hz'_def.2 (embedCyclicState s)⟩
      · have hsum_reidx : ∀ r' : FullRow (2 * n),
            (fullIncidenceMatrix (2 * n) *ᵥ z') r' =
              ∑ s : CyclicState n, fullIncidenceMatrix (2 * n) r' (embedCyclicState s) * z s := by
          intro r'
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embedCyclicState))]
          · rw [Finset.sum_image (fun a _ b _ h ↦ embedCyclicState_injective h)]
          · intro t _ ht_not
            rw [Finset.mem_image] at ht_not
            push Not at ht_not
            have hzt : z' t = 0 := isCNTFFeasible_consistify_eq_zero_of_not_range hz'
              (by rintro ⟨s, hs⟩; exact ht_not s (Finset.mem_univ s) hs)
            simp [hzt]
        cases r with
        | bunch k a b =>
          have hk_lt : k.val < n := ZMod.val_lt k
          let j : ZMod (2 * n) := (2 * k.val : ℕ)
          have hj_val : j.val = 2 * k.val := ZMod.val_cast_of_lt (by omega)
          have hj_even : Even j.val := by rw [hj_val]; exact even_two_mul k.val
          have hj_div : ((j.val / 2 : ℕ) : ZMod n) = k := by
            rw [hj_val, Nat.mul_div_right _ Nat.two_pos, ZMod.natCast_zmod_val]
          have hrow := hz'_def.1.1 (FullRow.bunch j a b)
          rw [hsum_reidx] at hrow
          have hmat : ∀ s, fullIncidenceMatrix (2 * n) (FullRow.bunch j a b) (embedCyclicState s) =
              fullIncidenceMatrix n (FullRow.bunch k a b) s := by
            intro s
            simp only [fullIncidenceMatrix_apply, FullRow.holds_bunch, embedCyclicState, hj_even,
              hj_div, ↓reduceIte]
          have hrhs : R.consistify.fullProbVec (FullRow.bunch j a b) =
              R.fullProbVec (FullRow.bunch k a b) := by
            simp only [CyclicSystem.fullProbVec_bunch, CyclicSystem.consistify_bunch, hj_even,
              hj_div, ↓reduceIte]
          simpa only [Matrix.mulVec, dotProduct, hmat, hrhs] using hrow
        | conn k a b =>
          let km1 : ZMod n := k - 1
          have hkm1_lt : km1.val < n := ZMod.val_lt km1
          let j : ZMod (2 * n) := (2 * km1.val + 1 : ℕ)
          have hj_val : j.val = 2 * km1.val + 1 := ZMod.val_cast_of_lt (by omega)
          have hj_odd : ¬ Even j.val := by
            rw [hj_val]; intro ⟨m, hm⟩; omega
          have hj_div : ((j.val / 2 : ℕ) : ZMod n) = km1 := by
            have hdiv : (2 * km1.val + 1) / 2 = km1.val := by omega
            rw [hj_val, hdiv, ZMod.natCast_zmod_val]
          have hrow := hz'_def.1.1 (FullRow.bunch j b a)
          rw [hsum_reidx] at hrow
          have hmat : ∀ s, fullIncidenceMatrix (2 * n) (FullRow.bunch j b a) (embedCyclicState s) =
              fullIncidenceMatrix n (FullRow.conn k a b) s := by
            intro s
            simp only [fullIncidenceMatrix_apply, FullRow.holds_bunch, FullRow.holds_conn,
              embedCyclicState, hj_odd, hj_div, ↓reduceIte, Bool.false_eq_true, km1,
              sub_add_cancel, and_comm]
          have hrhs : R.consistify.fullProbVec (FullRow.bunch j b a) =
              R.fullProbVec (FullRow.conn k a b) := by
            simp only [CyclicSystem.fullProbVec_bunch, CyclicSystem.fullProbVec_conn,
              CyclicSystem.consistify_bunch, hj_odd, hj_div, ↓reduceIte, km1, sub_add_cancel,
              CyclicSystem.connectionCoupling_toReal_apply, multimaximalCoupling_toReal_apply]
            rcases a with _ | _ <;> rcases b with _ | _ <;>
              simp [min_comm, sub_eq_add_neg]
          simpa only [Matrix.mulVec, dotProduct, hmat, hrhs] using hrow
        | margin k side val =>
          have hk_lt : k.val < n := ZMod.val_lt k
          let j : ZMod (2 * n) := (2 * k.val : ℕ)
          have hj_val : j.val = 2 * k.val := ZMod.val_cast_of_lt (by omega)
          have hj_even : Even j.val := by rw [hj_val]; exact even_two_mul k.val
          have hj_div : ((j.val / 2 : ℕ) : ZMod n) = k := by
            rw [hj_val, Nat.mul_div_right _ Nat.two_pos, ZMod.natCast_zmod_val]
          have hrow := hz'_def.1.1 (FullRow.margin j side val)
          rw [hsum_reidx] at hrow
          have hmat : ∀ s, fullIncidenceMatrix (2 * n) (FullRow.margin j side val)
              (embedCyclicState s) = fullIncidenceMatrix n (FullRow.margin k side val) s := by
            intro s
            simp only [fullIncidenceMatrix_apply, FullRow.holds_margin, embedCyclicState, hj_even,
              hj_div, ↓reduceIte]
          have hrhs : R.consistify.fullProbVec (FullRow.margin j side val) =
              R.fullProbVec (FullRow.margin k side val) := by
            cases side <;>
              simp [CyclicSystem.fstMarginal_def, CyclicSystem.sndMarginal_def,
                CyclicSystem.consistify_bunch, hj_even, hj_div]
          simpa only [Matrix.mulVec, dotProduct, hmat, hrhs] using hrow
      · linarith [hz'_def.1.2]
    change ∑ t : CyclicState (2 * n), z' t ≤
      sSup ((fun w : CyclicState n → ℝ ↦ ∑ s, w s) '' {w | IsCNTFFeasible R w})
    rw [hsum_eq]
    exact le_csSup ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact hw.sum_le_one⟩ ⟨z, hz, rfl⟩
  · refine csSup_le ⟨0, ⟨0, IsCNTFFeasible.zero _, by simp⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz_def := (isCNTFFeasible_iff _ _).mp hz
    rw [mem_quasiCouplingPyramid_iff] at hz_def
    classical
    let z' : CyclicState (2 * n) → ℝ := fun t ↦
      if h : ∃ s, embedCyclicState s = t then z (Classical.choose h) else 0
    have hz'_emb : ∀ s, z' (embedCyclicState s) = z s := by
      intro s
      have hex : ∃ s', embedCyclicState s' = embedCyclicState s := ⟨s, rfl⟩
      simp only [z', dite_eq_left_of_eq_true (eq_true hex)]
      exact congrArg z (embedCyclicState_injective (Classical.choose_spec hex))
    have hz'_sum : ∀ f : CyclicState (2 * n) → ℝ,
        ∑ t : CyclicState (2 * n), f t * z' t =
          ∑ s : CyclicState n, f (embedCyclicState s) * z s := by
      intro f
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embedCyclicState))]
      · rw [Finset.sum_image (fun a _ b _ h ↦ embedCyclicState_injective h)]
        refine Finset.sum_congr rfl fun s _ ↦ by rw [hz'_emb]
      · intro t _ ht_not
        rw [Finset.mem_image] at ht_not
        push Not at ht_not
        have hno : ¬ ∃ s, embedCyclicState s = t := fun ⟨s, hs⟩ ↦ ht_not s (Finset.mem_univ s) hs
        simp [z', dite_eq_right, hno]
    have hz' : IsCNTFFeasible R.consistify z' := by
      rw [isCNTFFeasible_iff, mem_quasiCouplingPyramid_iff]
      refine ⟨⟨fun r' ↦ ?_, ?_⟩, fun t ↦ ?_⟩
      · simp only [Matrix.mulVec, dotProduct]
        rw [hz'_sum]
        cases r' with
        | margin j side val =>
          by_cases hj : Even j.val
          · let k : ZMod n := (j.val / 2 : ℕ)
            have hrow := hz_def.1.1 (FullRow.margin k side val)
            have hmat : ∀ s, fullIncidenceMatrix (2 * n) (FullRow.margin j side val)
                (embedCyclicState s) = fullIncidenceMatrix n (FullRow.margin k side val) s := by
              intro s
              simp only [fullIncidenceMatrix_apply, FullRow.holds_margin, embedCyclicState, hj, k,
                ↓reduceIte]
            have hrhs : R.consistify.fullProbVec (FullRow.margin j side val) =
                R.fullProbVec (FullRow.margin k side val) := by
              cases side <;>
                simp [CyclicSystem.fstMarginal_def, CyclicSystem.sndMarginal_def,
                  CyclicSystem.consistify_bunch, hj, k]
            simpa only [Matrix.mulVec, dotProduct, hmat, hrhs] using hrow
          · let k : ZMod n := (j.val / 2 : ℕ)
            cases side
            · have hrow := hz_def.1.1 (FullRow.margin k true val)
              have hmat : ∀ s, fullIncidenceMatrix (2 * n) (FullRow.margin j false val)
                  (embedCyclicState s) = fullIncidenceMatrix n (FullRow.margin k true val) s := by
                intro s
                simp only [fullIncidenceMatrix_apply, FullRow.holds_margin, embedCyclicState, hj,
                  k, ↓reduceIte, Bool.false_eq_true]
              have hrhs : R.consistify.fullProbVec (FullRow.margin j false val) =
                  R.fullProbVec (FullRow.margin k true val) := by
                simp [CyclicSystem.fstMarginal_def, CyclicSystem.sndMarginal_def,
                  CyclicSystem.consistify_bunch, hj, k]
              simpa only [Matrix.mulVec, dotProduct, hmat, hrhs] using hrow
            · have hrow := hz_def.1.1 (FullRow.margin (k + 1) false val)
              have hmat : ∀ s, fullIncidenceMatrix (2 * n) (FullRow.margin j true val)
                  (embedCyclicState s) =
                  fullIncidenceMatrix n (FullRow.margin (k + 1) false val) s := by
                intro s
                simp only [fullIncidenceMatrix_apply, FullRow.holds_margin, embedCyclicState, hj,
                  k, ↓reduceIte]
              have hrhs : R.consistify.fullProbVec (FullRow.margin j true val) =
                  R.fullProbVec (FullRow.margin (k + 1) false val) := by
                simp [CyclicSystem.fstMarginal_def, CyclicSystem.sndMarginal_def,
                  CyclicSystem.consistify_bunch, hj, k]
              simpa only [Matrix.mulVec, dotProduct, hmat, hrhs] using hrow
        | bunch j a b =>
          by_cases hj : Even j.val
          · let k : ZMod n := (j.val / 2 : ℕ)
            have hrow := hz_def.1.1 (FullRow.bunch k a b)
            have hmat : ∀ s, fullIncidenceMatrix (2 * n) (FullRow.bunch j a b)
                (embedCyclicState s) = fullIncidenceMatrix n (FullRow.bunch k a b) s := by
              intro s
              simp only [fullIncidenceMatrix_apply, FullRow.holds_bunch, embedCyclicState, hj, k,
                ↓reduceIte]
            have hrhs : R.consistify.fullProbVec (FullRow.bunch j a b) =
                R.fullProbVec (FullRow.bunch k a b) := by
              simp [CyclicSystem.consistify_bunch, hj, k]
            simpa only [Matrix.mulVec, dotProduct, hmat, hrhs] using hrow
          · let k : ZMod n := (j.val / 2 : ℕ)
            have hrow := hz_def.1.1 (FullRow.conn (k + 1) b a)
            have hmat : ∀ s, fullIncidenceMatrix (2 * n) (FullRow.bunch j a b)
                (embedCyclicState s) = fullIncidenceMatrix n (FullRow.conn (k + 1) b a) s := by
              intro s
              simp only [fullIncidenceMatrix_apply, FullRow.holds_bunch, FullRow.holds_conn,
                embedCyclicState, hj, k, ↓reduceIte, Bool.false_eq_true, add_sub_cancel_right,
                and_comm]
            have hrhs : R.consistify.fullProbVec (FullRow.bunch j a b) =
                R.fullProbVec (FullRow.conn (k + 1) b a) := by
              simp only [CyclicSystem.fullProbVec_bunch, CyclicSystem.fullProbVec_conn,
                CyclicSystem.consistify_bunch, hj, k, ↓reduceIte,
                CyclicSystem.connectionCoupling_toReal_apply, add_sub_cancel_right,
                multimaximalCoupling_toReal_apply]
              rcases a with _ | _ <;> rcases b with _ | _ <;>
                simp [min_comm, sub_eq_add_neg]
            simpa only [Matrix.mulVec, dotProduct, hmat, hrhs] using hrow
        | conn j a b =>
          by_cases hj : Even j.val
          · have hj' : Even ((j - 1) + 1).val := by rwa [sub_add_cancel]
            have hjm1_odd : ¬ Even (j - 1).val := (even_zmod_two_mul_add_one (j - 1)).mp hj'
            have hjm1_div :
                (((j - 1).val / 2 : ℕ) : ZMod n) + 1 = ((j.val / 2 : ℕ) : ZMod n) := by
              have h := div_two_zmod_two_mul_add_one_of_odd (j - 1) hjm1_odd
              rw [sub_add_cancel] at h
              exact h.symm
            let k : ZMod n := (j.val / 2 : ℕ)
            by_cases hab : a = b
            · subst hab
              have hrow := hz_def.1.1 (FullRow.margin k false a)
              have hmat : ∀ s, fullIncidenceMatrix (2 * n) (FullRow.conn j a a)
                  (embedCyclicState s) ≤ fullIncidenceMatrix n (FullRow.margin k false a) s := by
                intro s
                simp only [fullIncidenceMatrix_apply, FullRow.holds_conn, FullRow.holds_margin,
                  embedCyclicState, hj, hjm1_odd, hjm1_div, ↓reduceIte, k, and_self]
                exact le_rfl
              have hrhs : R.fullProbVec (FullRow.margin k false a) =
                  R.consistify.fullProbVec (FullRow.conn j a a) := by
                rw [fullProbVec_conn_diag_of_isConsistentlyConnected
                  R.isConsistentlyConnected_consistify j a]
                simp [CyclicSystem.fstMarginal_def, CyclicSystem.consistify_bunch, hj, k]
              calc ∑ s, fullIncidenceMatrix (2 * n) (FullRow.conn j a a) (embedCyclicState s) * z s
                _ ≤ ∑ s, fullIncidenceMatrix n (FullRow.margin k false a) s * z s :=
                  Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hmat s) (hz_def.2 s)
                _ ≤ R.fullProbVec (FullRow.margin k false a) := by
                  simpa [Matrix.mulVec, dotProduct] using hrow
                _ = R.consistify.fullProbVec (FullRow.conn j a a) := hrhs
            · have hzero : ∀ s, fullIncidenceMatrix (2 * n) (FullRow.conn j a b)
                  (embedCyclicState s) = 0 := by
                intro s
                simp only [fullIncidenceMatrix_apply, FullRow.holds_conn, embedCyclicState, hj,
                  hjm1_odd, hjm1_div, ↓reduceIte, ite_eq_right_iff]
                rintro ⟨h1, h2⟩
                exact False.elim (hab (h1.symm.trans h2))
              simp only [hzero, zero_mul, Finset.sum_const_zero]
              exact fullProbVec_nonneg R.consistify (FullRow.conn j a b)
          · have hjm1_even : Even (j - 1).val := by
              by_contra hno
              have h1 := (even_zmod_two_mul_add_one (j - 1)).mpr hno
              rw [sub_add_cancel] at h1
              exact hj h1
            have hjm1_div : (((j - 1).val / 2 : ℕ) : ZMod n) = ((j.val / 2 : ℕ) : ZMod n) := by
              have h := div_two_zmod_two_mul_add_one_of_even (j - 1) hjm1_even
              rw [sub_add_cancel] at h
              exact h.symm
            let k : ZMod n := (j.val / 2 : ℕ)
            by_cases hab : a = b
            · subst hab
              have hrow := hz_def.1.1 (FullRow.margin k true a)
              have hmat : ∀ s, fullIncidenceMatrix (2 * n) (FullRow.conn j a a)
                  (embedCyclicState s) ≤ fullIncidenceMatrix n (FullRow.margin k true a) s := by
                intro s
                simp only [fullIncidenceMatrix_apply, FullRow.holds_conn, FullRow.holds_margin,
                  embedCyclicState, hj, hjm1_even, hjm1_div, ↓reduceIte, Bool.false_eq_true, k,
                  and_self]
                exact le_rfl
              have hrhs : R.fullProbVec (FullRow.margin k true a) =
                  R.consistify.fullProbVec (FullRow.conn j a a) := by
                rw [fullProbVec_conn_diag_of_isConsistentlyConnected
                  R.isConsistentlyConnected_consistify j a]
                simp [CyclicSystem.fstMarginal_def, CyclicSystem.sndMarginal_def,
                  CyclicSystem.consistify_bunch, hj, k]
              calc ∑ s, fullIncidenceMatrix (2 * n) (FullRow.conn j a a) (embedCyclicState s) * z s
                _ ≤ ∑ s, fullIncidenceMatrix n (FullRow.margin k true a) s * z s :=
                  Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hmat s) (hz_def.2 s)
                _ ≤ R.fullProbVec (FullRow.margin k true a) := by
                  simpa [Matrix.mulVec, dotProduct] using hrow
                _ = R.consistify.fullProbVec (FullRow.conn j a a) := hrhs
            · have hzero : ∀ s, fullIncidenceMatrix (2 * n) (FullRow.conn j a b)
                  (embedCyclicState s) = 0 := by
                intro s
                simp only [fullIncidenceMatrix_apply, FullRow.holds_conn, embedCyclicState, hj,
                  hjm1_even, hjm1_div, ↓reduceIte, Bool.false_eq_true, ite_eq_right_iff]
                rintro ⟨h1, h2⟩
                exact False.elim (hab (h1.symm.trans h2))
              simp only [hzero, zero_mul, Finset.sum_const_zero]
              exact fullProbVec_nonneg R.consistify (FullRow.conn j a b)
      · have hsum_z' : ∑ t : CyclicState (2 * n), z' t = ∑ s : CyclicState n, z s := by
          simpa using hz'_sum (fun _ ↦ 1)
        linarith [hz.sum_le_one]
      · dsimp only [z']
        split_ifs
        · exact hz_def.2 _
        · exact le_rfl
    have hsum_z' : ∑ t : CyclicState (2 * n), z' t = ∑ s : CyclicState n, z s := by
      simpa using hz'_sum (fun _ ↦ 1)
    change ∑ s : CyclicState n, z s ≤
      sSup ((fun w : CyclicState (2 * n) → ℝ ↦ ∑ t, w t) '' {w | IsCNTFFeasible R.consistify w})
    rw [← hsum_z']
    exact le_csSup ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact hw.sum_le_one⟩ ⟨z', hz', rfl⟩

end Papers.arxiv_2305_16574
