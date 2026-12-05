module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Davide Cenzato, Sung-Hwan
   Kim, Bojana Kodric, Riccardo Maso, Nicola Prezza, "Random Wheeler Automata",
   arXiv:2307.07267, https://arxiv.org/abs/2307.07267. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2307_07267.Counting
import Mathlib.Data.Fintype.Perm

/-!
# Basic Uniform WDFA Sampler (Algorithms 1–3 and Lemma `lem: uniform`)

This module formalizes Section 3.1 (Algorithms 1–3: `sample_D`, `sample_O`, `sample_I`) and
Lemma `lem: uniform` (`main.tex:606-612`) of *Random Wheeler Automata* (`arXiv:2307.07267`):

* General `PMF (Option α)` rejection-sampling laws (`trialRejectProb`, `trialAcceptProb`,
  `rejectionDist`, `runTrials`, and uniformity preservation).
* Uniform bit-vector shuffling (`shuffleVec`) proved equal to
  `Cslib.Probability.PMF.uniformOfFinset` on all bit-vectors of a prescribed `L₁`-norm
  (`shuffleVec_eq_uniform`).
* Column-major `reshape`, Algorithm 2 (`sampleOTrial`, `sampleO`), mask/wildcard `fill`,
  Algorithm 3 (`sampleI`), and Algorithm 1 (`sampleD`).
* `sampleD_eq_uniform` (Lemma `lem: uniform`): Algorithm 1 generates uniformly distributed WDFAs
  from `\mathcal{D}_{n, m, \sigma}` (`Cslib.Probability.PMF.uniformOfFintype (WDFA n m σ)`).
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2307_07267

open Cslib.Probability.PMF

/-! ## General Rejection Sampling on `PMF (Option α)` -/

/-- Rejection probability `Pr[trial = none]` of a single rejection-sampling trial. -/
@[expose]
noncomputable def trialRejectProb {α : Type*} (trial : PMF (Option α)) : ℝ≥0∞ :=
  trial none

/-- Acceptance probability `∑_{a} Pr[trial = some a]` of a single rejection-sampling trial. -/
@[expose]
noncomputable def trialAcceptProb {α : Type*} (trial : PMF (Option α)) : ℝ≥0∞ :=
  ∑' a : α, trial (some a)

private theorem tsum_option_ennreal {α : Type*} (f : Option α → ℝ≥0∞) :
    ∑' x : Option α, f x = f none + ∑' a : α, f (some a) := by
  rw [tsum_eq_add_tsum_ite none]
  congr 1
  refine tsum_eq_tsum_of_ne_zero_bij (fun a : Function.support (fun a : α ↦ f (some a)) ↦ some a.1)
    ?_ ?_ ?_
  · intro a₁ a₂ h
    exact Subtype.ext (Option.some.inj h)
  · intro x hx
    cases x with
    | none => simp at hx
    | some a =>
      simp only [Set.mem_range, Subtype.exists]
      exact ⟨a, by simpa using hx, rfl⟩
  · intro a
    simp

theorem trialAcceptProb_add_rejectProb {α : Type*} (trial : PMF (Option α)) :
    trialAcceptProb trial + trialRejectProb trial = 1 := by
  have hsum : ∑' x : Option α, trial x = 1 := trial.tsum_coe
  rw [tsum_option_ennreal] at hsum
  simpa [trialAcceptProb, trialRejectProb, add_comm] using hsum

theorem trialRejectProb_le_one {α : Type*} (trial : PMF (Option α)) :
    trialRejectProb trial ≤ 1 := by
  have h := trialAcceptProb_add_rejectProb trial
  exact le_trans le_add_self (le_of_eq h)

theorem trialAcceptProb_le_one {α : Type*} (trial : PMF (Option α)) :
    trialAcceptProb trial ≤ 1 := by
  have h := trialAcceptProb_add_rejectProb trial
  exact le_trans le_self_add (le_of_eq h)

theorem trialAcceptProb_ne_top {α : Type*} (trial : PMF (Option α)) :
    trialAcceptProb trial ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (trialAcceptProb_le_one trial)

theorem trialRejectProb_ne_top {α : Type*} (trial : PMF (Option α)) :
    trialRejectProb trial ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (trialRejectProb_le_one trial)

theorem one_sub_trialRejectProb {α : Type*} (trial : PMF (Option α)) :
    1 - trialRejectProb trial = trialAcceptProb trial := by
  have h := trialAcceptProb_add_rejectProb trial
  rw [← h, ENNReal.add_sub_cancel_right (trialRejectProb_ne_top trial)]

/-- Post-processing accepted outcomes of a rejection trial without introducing new rejections
preserves `trialRejectProb`. -/
theorem trialRejectProb_bind_post {α β : Type*} (trial : PMF (Option α))
    (f : Option α → PMF (Option β)) (hnone : f none = PMF.pure none)
    (hsome : ∀ a : α, f (some a) none = 0) :
    trialRejectProb (trial.bind f) = trialRejectProb trial := by
  unfold trialRejectProb
  rw [PMF.bind_apply, tsum_eq_single none]
  · simp [hnone]
  · intro x hx
    cases x with
    | none => exact False.elim (hx rfl)
    | some a => rw [hsome a, mul_zero]

/-- The exact conditional output distribution obtained by repeating `trial` until acceptance. -/
@[expose]
noncomputable def rejectionDist {α : Type*} (trial : PMF (Option α))
    (hacc : trialAcceptProb trial ≠ 0) : PMF α :=
  ⟨fun a ↦ trial (some a) / trialAcceptProb trial, by
    rw [CompleteLattice.summable.hasSum_iff]
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv]
    exact ENNReal.div_self hacc (trialAcceptProb_ne_top trial)⟩

@[simp]
theorem rejectionDist_apply {α : Type*} (trial : PMF (Option α))
    (hacc : trialAcceptProb trial ≠ 0) (a : α) :
    rejectionDist trial hacc a = trial (some a) / trialAcceptProb trial :=
  rfl

/-- Running at most `t` independent rejection-sampling trials, returning `some a` on the first
accepted trial and `none` if all `t` trials reject. -/
@[expose]
noncomputable def runTrials {α : Type*} (trial : PMF (Option α)) : ℕ → PMF (Option α)
  | 0 => PMF.pure none
  | t + 1 =>
      trial.bind fun
        | none => runTrials trial t
        | some a => PMF.pure (some a)

theorem runTrials_none {α : Type*} (trial : PMF (Option α)) (t : ℕ) :
    runTrials trial t none = (trialRejectProb trial) ^ t := by
  induction t with
  | zero => simp [runTrials]
  | succ t ih =>
    rw [runTrials, PMF.bind_apply, tsum_option_ennreal]
    simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, tsum_zero, add_zero, ih,
      trialRejectProb, pow_succ']

/-- Total accepted probability mass plus rejection probability after `t` trials equals `1`. -/
theorem runTrials_tsum_some_add_none {α : Type*} (trial : PMF (Option α)) (t : ℕ) :
    (∑' a : α, runTrials trial t (some a)) + runTrials trial t none = 1 :=
  trialAcceptProb_add_rejectProb (runTrials trial t)

theorem runTrials_some {α : Type*} (trial : PMF (Option α)) (t : ℕ) (a : α) :
    runTrials trial t (some a) =
      trial (some a) * ∑ j ∈ Finset.range t, (trialRejectProb trial) ^ j := by
  induction t with
  | zero => simp [runTrials]
  | succ t ih =>
    rw [runTrials, PMF.bind_apply, tsum_option_ennreal]
    have htsum : (∑' b : α, trial (some b) * PMF.pure (some b) (some a)) = trial (some a) := by
      rw [tsum_eq_single a]
      · simp
      · intro b hb
        simp [PMF.pure_apply, hb.symm]
    rw [htsum, ih, Finset.sum_range_succ', pow_zero, mul_add, mul_one]
    congr 1
    rw [trialRejectProb, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']

/-- Algebraic geometric-sum identity `(1 - r) * ∑_{j < t} r^j = 1 - r^t` in `ℝ≥0∞` for `r ≤ 1`. -/
private theorem one_sub_mul_geom_sum {r : ℝ≥0∞} (hr : r ≤ 1) (t : ℕ) :
    (1 - r) * ∑ j ∈ Finset.range t, r ^ j = 1 - r ^ t := by
  have hadd : (1 - r) * (∑ j ∈ Finset.range t, r ^ j) + r ^ t = 1 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, add_assoc]
      have hpow_le : r ^ t ≤ 1 := pow_le_one₀ zero_le hr
      have hpow_top : r ^ t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hpow_le
      have hstep : r ^ (t + 1) ≤ r ^ t := by
        rw [pow_succ']
        exact mul_le_of_le_one_left zero_le hr
      have hpair : (1 - r) * r ^ t + r ^ (t + 1) = r ^ t := by
        rw [ENNReal.sub_mul (fun _ _ ↦ hpow_top), one_mul, ← pow_succ',
          tsub_add_cancel_of_le hstep]
      rw [hpair, ih]
  have hpow_top : r ^ t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one₀ zero_le hr)
  exact ENNReal.eq_sub_of_add_eq hpow_top hadd

/-- After `t` trials, the accepted probability mass at `a` equals `(1 - p_rej^t) * rejectionDist a`.
-/
theorem runTrials_some_eq {α : Type*} (trial : PMF (Option α))
    (hacc : trialAcceptProb trial ≠ 0) (t : ℕ) (a : α) :
    runTrials trial t (some a) =
      (1 - (trialRejectProb trial) ^ t) * rejectionDist trial hacc a := by
  rw [runTrials_some, rejectionDist_apply, ← one_sub_mul_geom_sum (trialRejectProb_le_one trial) t,
    one_sub_trialRejectProb]
  have h1 :
      trialAcceptProb trial * (∑ j ∈ Finset.range t, (trialRejectProb trial) ^ j) *
          (trial (some a) / trialAcceptProb trial) =
        trial (some a) * ∑ j ∈ Finset.range t, (trialRejectProb trial) ^ j := by
    rw [mul_assoc, mul_comm (∑ j ∈ Finset.range t, (trialRejectProb trial) ^ j), ← mul_assoc,
      mul_div_assoc', mul_comm (trialAcceptProb trial), ← mul_div_assoc',
      ENNReal.div_self hacc (trialAcceptProb_ne_top trial), mul_one]
  exact h1.symm

/-- If a rejection trial assigns identical positive mass `c` to every `a : α`, its conditional
output distribution `rejectionDist` is uniform on `α`. -/
theorem rejectionDist_eq_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α]
    (trial : PMF (Option α)) (hacc : trialAcceptProb trial ≠ 0)
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) (hconst : ∀ a : α, trial (some a) = c) :
    rejectionDist trial hacc = uniformOfFintype α := by
  ext a
  rw [rejectionDist_apply, uniformOfFintype_apply, hconst a]
  have hacc_eq : trialAcceptProb trial = (Fintype.card α : ℝ≥0∞) * c := by
    unfold trialAcceptProb
    rw [tsum_fintype]
    simp [hconst]
  rw [hacc_eq, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc, mul_comm c, mul_assoc,
    ENNReal.mul_inv_cancel hc0 hc_top, mul_one]

/-! ## Uniform Bit-Vector Shuffling (`shuffle`, `main.tex:445`) -/

/-- Canonical initial bit-vector `1^k 0^{N - k}` of length `N`. -/
@[expose]
def initBitVec (N k : ℕ) : Fin N → Bool :=
  fun i ↦ decide (i.val < k)

/-- Finset of all length-`N` bit-vectors with exact `L₁`-norm `k`. -/
@[expose]
def bitVecWithNormFinset (N k : ℕ) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun x : Fin N → Bool ↦ bitNorm x = k

/-- Membership characterization for `bitVecWithNormFinset N k`. -/
theorem mem_bitVecWithNormFinset_iff {N k : ℕ} {x : Fin N → Bool} :
    x ∈ bitVecWithNormFinset N k ↔ bitNorm x = k := by
  simp [bitVecWithNormFinset]

theorem card_bitVecWithNormFinset (N k : ℕ) :
    (bitVecWithNormFinset N k).card = N.choose k := by
  classical
  have heq :
      (bitVecWithNormFinset N k).card = ((Finset.univ : Finset (Fin N)).powersetCard k).card := by
    refine Finset.card_bij
      (fun x _ ↦ Finset.univ.filter fun i : Fin N ↦ x i = true) ?_ ?_ ?_
    · intro x hx
      simp only [bitVecWithNormFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hx⟩
    · intro x₁ _ x₂ _ h
      funext i
      have hi := Finset.ext_iff.mp h i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Bool.eq_iff_iff.mpr hi
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun i ↦ decide (i ∈ S), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [bitNorm_decide_mem, hS.2]
      · ext i; simp
  rw [heq, Finset.card_powersetCard, Finset.card_fin]

theorem nonempty_bitVecWithNormFinset {N k : ℕ} (hk : k ≤ N) :
    (bitVecWithNormFinset N k).Nonempty := by
  rw [← Finset.card_pos, card_bitVecWithNormFinset]
  exact Nat.choose_pos hk

/-- Uniformly shuffled bit-vector `shuffle(1^k 0^{N - k})` (`main.tex:445`). -/
@[expose]
noncomputable def shuffleVec (N k : ℕ) : PMF (Fin N → Bool) :=
  (uniformOfFintype (Equiv.Perm (Fin N))).map fun π i ↦ initBitVec N k (π i)

/-- Number of permutations `π` satisfying `fun i ↦ initBitVec N k (π i) = x` equals
`k! * (N - k)!` whenever `bitNorm x = k` and `k ≤ N`. -/
private theorem card_perm_comp_initBitVec {N k : ℕ} (hk : k ≤ N) {x : Fin N → Bool}
    (hx : bitNorm x = k) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ (fun i ↦ initBitVec N k (π i)) = x).card =
      k.factorial * (N - k).factorial := by
  classical
  have hcard_S1 : Fintype.card { i : Fin N // x i = true } = k := by
    rw [Fintype.card_subtype]
    exact hx
  have hcard_S0 : Fintype.card { i : Fin N // x i ≠ true } = N - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard_S1]
  have hcard_T1 : Fintype.card { j : Fin N // j.val < k } = k := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun j : Fin N ↦ j.val < k).card = (Finset.range k).card := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
        exact hj
      · intro _ _ _ _ h; exact Fin.ext h
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨⟨r, lt_of_lt_of_le hr hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
    rw [heq, Finset.card_range]
  have hcard_T0 : Fintype.card { j : Fin N // ¬ j.val < k } = N - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard_T1]
  have heq_type :
      { π : Equiv.Perm (Fin N) // (fun i ↦ initBitVec N k (π i)) = x } ≃
        ({ i : Fin N // x i = true } ≃ { j : Fin N // j.val < k }) ×
        ({ i : Fin N // x i ≠ true } ≃ { j : Fin N // ¬ j.val < k }) :=
    { toFun := fun ⟨π, hπ⟩ ↦
        have hiff : ∀ i : Fin N, (π i).val < k ↔ x i = true := fun i ↦ by
          have hi : decide ((π i).val < k) = x i := congrFun hπ i
          rw [← hi, decide_eq_true_eq]
        ( { toFun := fun i ↦ ⟨π i.1, (hiff i.1).mpr i.2⟩
            invFun := fun j ↦ ⟨π.symm j.1, (hiff (π.symm j.1)).mp (by simpa using j.2)⟩
            left_inv := fun i ↦ Subtype.ext (π.symm_apply_apply i.1)
            right_inv := fun j ↦ Subtype.ext (π.apply_symm_apply j.1) },
          { toFun := fun i ↦ ⟨π i.1, fun hlt ↦ i.2 ((hiff i.1).mp hlt)⟩
            invFun := fun j ↦
              ⟨π.symm j.1, fun ht ↦ j.2 (by simpa using (hiff (π.symm j.1)).mpr ht)⟩
            left_inv := fun i ↦ Subtype.ext (π.symm_apply_apply i.1)
            right_inv := fun j ↦ Subtype.ext (π.apply_symm_apply j.1) } )
      invFun := fun ⟨e₁, e₀⟩ ↦
        ⟨ (Equiv.sumCompl (fun i : Fin N ↦ x i = true)).symm.trans
            ((Equiv.sumCongr e₁ e₀).trans
              (Equiv.sumCompl (fun j : Fin N ↦ j.val < k))),
          by
            funext i
            by_cases hi : x i = true
            · have hval :
                  ((Equiv.sumCompl (fun i : Fin N ↦ x i = true)).symm.trans
                    ((Equiv.sumCongr e₁ e₀).trans
                      (Equiv.sumCompl (fun j : Fin N ↦ j.val < k)))) i = (e₁ ⟨i, hi⟩).1 := by
                simp only [Equiv.trans_apply]
                rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin N ↦ x i = true) hi]
                rfl
              have hpos : (e₁ ⟨i, hi⟩).1.val < k := (e₁ ⟨i, hi⟩).2
              simp [initBitVec, hval, hi, hpos]
            · have hval :
                  ((Equiv.sumCompl (fun i : Fin N ↦ x i = true)).symm.trans
                    ((Equiv.sumCongr e₁ e₀).trans
                      (Equiv.sumCompl (fun j : Fin N ↦ j.val < k)))) i = (e₀ ⟨i, hi⟩).1 := by
                simp only [Equiv.trans_apply]
                rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin N ↦ x i = true) hi]
                rfl
              have hneg : ¬ (e₀ ⟨i, hi⟩).1.val < k := (e₀ ⟨i, hi⟩).2
              have hxf : x i = false := Bool.eq_false_iff.mpr hi
              simp [initBitVec, hval, hxf, hneg] ⟩
      left_inv := fun ⟨π, _⟩ ↦ by
        apply Subtype.ext
        ext i
        simp only [Equiv.trans_apply]
        by_cases hi : x i = true
        · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin N ↦ x i = true) hi]
          rfl
        · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin N ↦ x i = true) hi]
          rfl
      right_inv := fun ⟨e₁, e₀⟩ ↦ by
        apply Prod.ext
        · ext ⟨i, hi⟩
          simp only [Equiv.coe_fn_mk, Equiv.trans_apply]
          rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin N ↦ x i = true) hi]
          rfl
        · ext ⟨i, hi⟩
          simp only [Equiv.coe_fn_mk, Equiv.trans_apply]
          rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin N ↦ x i = true) hi]
          rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr heq_type, Fintype.card_prod]
  have eS1 : { i : Fin N // x i = true } ≃ { j : Fin N // j.val < k } :=
    Fintype.equivOfCardEq (by rw [hcard_S1, hcard_T1])
  have eS0 : { i : Fin N // x i ≠ true } ≃ { j : Fin N // ¬ j.val < k } :=
    Fintype.equivOfCardEq (by rw [hcard_S0, hcard_T0])
  rw [Fintype.card_congr (Equiv.equivCongr eS1 (Equiv.refl _)),
    Fintype.card_congr (Equiv.equivCongr eS0 (Equiv.refl _)),
    Fintype.card_perm, Fintype.card_perm, hcard_T1, hcard_T0]

/-- `shuffleVec N k` is the uniform distribution on all length-`N` bit-vectors of norm `k`. -/
theorem shuffleVec_eq_uniform {N k : ℕ} (hk : k ≤ N) :
    shuffleVec N k =
      uniformOfFinset (bitVecWithNormFinset N k) (nonempty_bitVecWithNormFinset hk) := by
  classical
  ext x
  rw [shuffleVec, PMF.map_apply, uniformOfFinset_apply, card_bitVecWithNormFinset]
  rw [tsum_fintype]
  simp only [uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin]
  rw [← Finset.sum_filter]
  have hfilt :
      (Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ x = (fun i ↦ initBitVec N k (π i))) =
        Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ (fun i ↦ initBitVec N k (π i)) = x := by
    ext π; simp [eq_comm]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  by_cases hx : x ∈ bitVecWithNormFinset N k
  · simp only [hx, ↓reduceIte]
    have hnorm : bitNorm x = k := (Finset.mem_filter.mp hx).2
    rw [card_perm_comp_initBitVec hk hnorm]
    have hfac := Nat.choose_mul_factorial_mul_factorial hk
    have hpos_k : ((k.factorial * (N - k).factorial : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (N - k))).ne'
    have htop_k : ((k.factorial * (N - k).factorial : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hcast :
        ((k.factorial * (N - k).factorial : ℕ) : ℝ≥0∞) * (N.choose k : ℝ≥0∞) =
          (N.factorial : ℝ≥0∞) := by
      exact_mod_cast (by rw [Nat.mul_comm, ← Nat.mul_assoc]; exact hfac)
    rw [← hcast, ENNReal.mul_inv (Or.inl hpos_k) (Or.inl htop_k), ← mul_assoc,
      ENNReal.mul_inv_cancel hpos_k htop_k, one_mul]
  · simp only [hx, ↓reduceIte]
    have hnorm : bitNorm x ≠ k := by
      simpa [bitVecWithNormFinset] using hx
    have hempty :
        (Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
          (fun i ↦ initBitVec N k (π i)) = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro π _ hπ
      apply hnorm
      rw [← hπ, bitNorm_comp_equiv π (initBitVec N k),
        bitNorm_eq_card_of_iff (S := Finset.univ.filter fun j : Fin N ↦ j.val < k)
          (fun j ↦ by simp [initBitVec])]
      have hcard : (Finset.univ.filter fun j : Fin N ↦ j.val < k).card = (Finset.range k).card := by
        refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
          exact hj
        · intro _ _ _ _ h; exact Fin.ext h
        · intro r hr
          rw [Finset.mem_range] at hr
          exact ⟨⟨r, lt_of_lt_of_le hr hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
      rw [hcard, Finset.card_range]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]

/-! ## Algorithm 2 (`sample_O`, `main.tex:466-474`) -/

/-- Column-major coordinate bijection `Fin n × Fin σ ≃ Fin (n * σ)` sending `(u, j)` to
`j * n + u` (`main.tex:462`). -/
@[expose]
def colMajorEquiv (n σ : ℕ) : Fin n × Fin σ ≃ Fin (n * σ) where
  toFun p := ⟨p.2.val * n + p.1.val, by
    have h1 : p.2.val * n + p.1.val < (p.2.val + 1) * n := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left p.1.isLt _
    have h2 : (p.2.val + 1) * n ≤ σ * n := Nat.mul_le_mul_right n p.2.isLt
    calc
      p.2.val * n + p.1.val < (p.2.val + 1) * n := h1
      _ ≤ σ * n := h2
      _ = n * σ := Nat.mul_comm σ n⟩
  invFun t :=
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      have hlt : t.val < n * σ := t.isLt
      have hzero : n * σ = 0 := by simp [hn0]
      omega
    (⟨t.val % n, Nat.mod_lt t.val hn⟩,
     ⟨t.val / n, (Nat.div_lt_iff_lt_mul hn).mpr (lt_of_lt_of_eq t.isLt (Nat.mul_comm n σ))⟩)
  left_inv := fun ⟨u, j⟩ ↦ by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ u)
    apply Prod.ext
    · apply Fin.ext
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
    · apply Fin.ext
      change (j.val * n + u.val) / n = j.val
      rw [Nat.mul_comm j.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt u.isLt, add_zero]
  right_inv := fun t ↦ by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm]
    exact Nat.div_add_mod t.val n

/-- Explicit coordinate formula for `colMajorEquiv`: `(u, j) ↦ j * n + u`. -/
theorem colMajorEquiv_val {n σ : ℕ} (p : Fin n × Fin σ) :
    (colMajorEquiv n σ p).val = p.2.val * n + p.1.val := rfl

/-- Column-major reshape `reshape_{n, σ}` mapping a length-`nσ` bit-vector to an `n × σ`
bit-matrix (`main.tex:462`). -/
@[expose]
def reshape (n σ : ℕ) (x : Fin (n * σ) → Bool) : Matrix (Fin n) (Fin σ) Bool :=
  fun u j ↦ x (colMajorEquiv n σ (u, j))

/-- Entrywise evaluation of `reshape n σ x`. -/
theorem reshape_apply {n σ : ℕ} (x : Fin (n * σ) → Bool) (u : Fin n) (j : Fin σ) :
    reshape n σ x u j = x (colMajorEquiv n σ (u, j)) := rfl

/-- `reshape n σ` is an equivalence `(Fin (n * σ) → Bool) ≃ Matrix (Fin n) (Fin σ) Bool`. -/
@[expose]
def reshapeEquiv (n σ : ℕ) : (Fin (n * σ) → Bool) ≃ Matrix (Fin n) (Fin σ) Bool where
  toFun := reshape n σ
  invFun O t := O ((colMajorEquiv n σ).symm t).1 ((colMajorEquiv n σ).symm t).2
  left_inv x := by
    funext t
    simp [reshape]
  right_inv O := by
    funext u j
    simp [reshape]

theorem matNorm_reshape {n σ : ℕ} (x : Fin (n * σ) → Bool) :
    matNorm (reshape n σ x) = bitNorm x :=
  matNorm_comp_equiv (colMajorEquiv n σ) x

/-- One iteration of Algorithm 2 (`sample_O`, `main.tex:466-474`): shuffles `1^m 0^{nσ - m}`,
reshapes to an `n × σ` matrix, and returns `some O` iff every column has at least one `1`-bit. -/
@[expose]
noncomputable def sampleOTrial (n σ m : ℕ) : PMF (Option (OutMatrix n σ m)) :=
  (shuffleVec (n * σ) m).map fun x ↦
    let O := reshape n σ x
    if h : matNorm O = m ∧ ∀ j : Fin σ, 1 ≤ colNorm O j then
      some ⟨O, h.1, h.2⟩
    else
      none

theorem sampleOTrial_some {n σ m : ℕ} (hm : m ≤ n * σ) (O : OutMatrix n σ m) :
    sampleOTrial n σ m (some O) = (((n * σ).choose m : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [sampleOTrial, shuffleVec_eq_uniform hm, PMF.map_apply]
  set x₀ : Fin (n * σ) → Bool := (reshapeEquiv n σ).symm O.val
  have hx₀_reshape : reshape n σ x₀ = O.val := (reshapeEquiv n σ).apply_symm_apply O.val
  have hx₀_mem : x₀ ∈ bitVecWithNormFinset (n * σ) m := by
    simp only [bitVecWithNormFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← matNorm_reshape, hx₀_reshape]
    exact O.norm_eq
  rw [tsum_eq_single x₀]
  · have hcond : matNorm (reshape n σ x₀) = m ∧ ∀ j : Fin σ, 1 ≤ colNorm (reshape n σ x₀) j := by
      rw [hx₀_reshape]
      exact ⟨O.norm_eq, O.colNorm_pos⟩
    have hEq :
        (if h : matNorm (reshape n σ x₀) = m ∧ ∀ j : Fin σ, 1 ≤ colNorm (reshape n σ x₀) j then
          some (⟨reshape n σ x₀, h.1, h.2⟩ : OutMatrix n σ m) else none) = some O := by
      rw [dite_eq_left hcond]
      exact congrArg some (OutMatrix.ext hx₀_reshape)
    rw [ite_eq_left hEq.symm, uniformOfFinset_apply, ite_eq_left hx₀_mem,
      card_bitVecWithNormFinset]
  · intro x hx
    by_cases hcond : matNorm (reshape n σ x) = m ∧ ∀ j : Fin σ, 1 ≤ colNorm (reshape n σ x) j
    · rw [dite_eq_left hcond]
      split_ifs with h1
      · exfalso
        apply hx
        apply (reshapeEquiv n σ).injective
        have hO : O.val = reshape n σ x := congrArg OutMatrix.val (Option.some.inj h1)
        change reshape n σ x = reshape n σ x₀
        rw [hx₀_reshape, hO]
      · rfl
    · rw [dite_eq_right hcond]
      simp

theorem trialAcceptProb_sampleOTrial {n σ m : ℕ} (hm : m ≤ n * σ) :
    trialAcceptProb (sampleOTrial n σ m) =
      (Fintype.card (OutMatrix n σ m) : ℝ≥0∞) / (((n * σ).choose m : ℕ) : ℝ≥0∞) := by
  unfold trialAcceptProb
  rw [tsum_fintype]
  simp [sampleOTrial_some hm, div_eq_mul_inv]

theorem trialAcceptProb_sampleOTrial_ne_zero {n σ m : ℕ} (hσm : σ ≤ m) (hm : m ≤ n * σ) :
    trialAcceptProb (sampleOTrial n σ m) ≠ 0 := by
  rw [trialAcceptProb_sampleOTrial hm]
  have hne : Nonempty (OutMatrix n σ m) := nonempty_outMatrix hσm hm
  have hcard : Fintype.card (OutMatrix n σ m) ≠ 0 := Fintype.card_ne_zero
  exact ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr hcard, ENNReal.natCast_ne_top _⟩

/-- **Algorithm 2 (`sample_O`, `main.tex:466-474`)**: output distribution of repeating
`sampleOTrial` until every column has at least one `1`-bit. -/
@[expose]
noncomputable def sampleO (n σ m : ℕ) (hσm : σ ≤ m) (hm : m ≤ n * σ) : PMF (OutMatrix n σ m) :=
  rejectionDist (sampleOTrial n σ m) (trialAcceptProb_sampleOTrial_ne_zero hσm hm)

/-- Binding a continuation onto `sampleOTrial n σ m` factors through `shuffleVec (n * σ) m`. -/
theorem sampleOTrial_bind {β : Type*} (n σ m : ℕ) (f : Option (OutMatrix n σ m) → PMF β) :
    (sampleOTrial n σ m).bind f =
      (shuffleVec (n * σ) m).bind fun x ↦
        let O := reshape n σ x
        if h : matNorm O = m ∧ ∀ j : Fin σ, 1 ≤ colNorm O j then
          f (some ⟨O, h.1, h.2⟩)
        else
          f none := by
  unfold sampleOTrial
  rw [PMF.bind_map]
  congr 1
  funext x
  dsimp only [Function.comp_def]
  split_ifs <;> rfl

/-- Pointwise evaluation of `sampleO` as the conditional probability of `sampleOTrial`. -/
theorem sampleO_apply {n σ m : ℕ} (hσm : σ ≤ m) (hm : m ≤ n * σ) (O : OutMatrix n σ m) :
    sampleO n σ m hσm hm O =
      sampleOTrial n σ m (some O) / trialAcceptProb (sampleOTrial n σ m) :=
  rfl

/-- Algorithm 2 (`sample_O`) generates uniformly distributed matrices in
`\mathcal{O}_{n, \sigma, m}`. -/
theorem sampleO_eq_uniform {n σ m : ℕ} (hσm : σ ≤ m) (hm : m ≤ n * σ) :
    have : Nonempty (OutMatrix n σ m) := nonempty_outMatrix hσm hm
    sampleO n σ m hσm hm = uniformOfFintype (OutMatrix n σ m) := by
  have : Nonempty (OutMatrix n σ m) := nonempty_outMatrix hσm hm
  refine rejectionDist_eq_uniformOfFintype (sampleOTrial n σ m)
    (trialAcceptProb_sampleOTrial_ne_zero hσm hm)
    ((((n * σ).choose m : ℕ) : ℝ≥0∞)⁻¹) ?_ ?_ (sampleOTrial_some hm)
  · exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  · exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')

/-! ## Algorithm 3 (`sample_I`, `main.tex:481-487`) -/

/-- The mask bit-vector of `O ∈ \mathcal{O}_{n, \sigma, m}` (`main.tex:484`): `true` at the `σ`
forced positions `O.colStart j` (`1` in the mask) and `false` at the `m - σ` wildcard positions
(`#` in the mask). -/
@[expose]
def mask {n σ m : ℕ} (O : OutMatrix n σ m) : Fin m → Bool :=
  fun k ↦ decide (∃ j : Fin σ, O.colStart j = k)

/-- Characterization of `true` positions in `mask O`: exactly the column-start positions. -/
theorem mask_eq_true_iff {n σ m : ℕ} (O : OutMatrix n σ m) (k : Fin m) :
    mask O k = true ↔ ∃ j : Fin σ, O.colStart j = k := by
  simp [mask]

theorem bitNorm_mask {n σ m : ℕ} (O : OutMatrix n σ m) : bitNorm (mask O) = σ := by
  rw [bitNorm_eq_card_of_iff (S := Finset.univ.image O.colStart) (fun k ↦ by
    simp [mask_eq_true_iff])]
  rw [Finset.card_image_of_injective _ O.colStart_strictMono.injective, Finset.card_fin]

/-- Number of wildcard (`#`) positions strictly preceding `k` equals
`k.val - bitRank (mask O) (k.val + 1)` when `mask O k = false`. -/
theorem card_wildcards_lt {n σ m : ℕ} (O : OutMatrix n σ m) {k : Fin m} (hk : mask O k = false) :
    (Finset.univ.filter fun t : Fin m ↦ t.val < k.val ∧ mask O t = false).card =
      k.val - bitRank (mask O) (k.val + 1) := by
  have hstep := bitRank_succ (mask O) k.isLt
  simp only [hk, Bool.false_eq_true, ↓reduceIte, add_zero] at hstep
  rw [hstep]
  have hpart := card_filter_lt_false_add_bitRank (mask O) k.val
  have htot : (Finset.univ.filter fun t : Fin m ↦ t.val < k.val).card = k.val := by
    have hbij :
        (Finset.univ.filter fun t : Fin m ↦ t.val < k.val).card = (Finset.range k.val).card := by
      refine Finset.card_bij (fun t _ ↦ t.val) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ht ⊢
        exact ht
      · intro _ _ _ _ h; exact Fin.ext h
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨⟨r, lt_trans hr k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
    rw [hbij, Finset.card_range]
  omega

/-- The wildcard index map `k ↦ k.val - bitRank (mask O) (k.val + 1)` gives a bijection between
the wildcard positions `{k : Fin m // mask O k = false}` and `Fin (m - σ)`. -/
@[expose]
noncomputable def wildcardIndexEquiv {n σ m : ℕ} (O : OutMatrix n σ m) :
    { k : Fin m // mask O k = false } ≃ Fin (m - σ) := by
  have hcard_wild :
      (Finset.univ.filter fun k : Fin m ↦ mask O k = false).card = m - σ := by
    have hcomp := card_filter_false_add_bitNorm (mask O)
    rw [bitNorm_mask] at hcomp
    omega
  refine Equiv.ofBijective
    (fun k ↦ ⟨k.1.val - bitRank (mask O) (k.1.val + 1), ?_⟩) ?_
  · rw [← card_wildcards_lt O k.2, ← hcard_wild]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun t ht ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht.2
    · have hmem : k.1 ∈ Finset.univ.filter fun t : Fin m ↦ mask O t = false := by simp [k.2]
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      omega
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro k₁ k₂ heq
      have hval :
          (Finset.univ.filter fun t : Fin m ↦ t.val < k₁.1.val ∧ mask O t = false).card =
            (Finset.univ.filter fun t : Fin m ↦ t.val < k₂.1.val ∧ mask O t = false).card := by
        rw [card_wildcards_lt O k₁.2, card_wildcards_lt O k₂.2]
        exact congrArg Fin.val heq
      rcases lt_trichotomy k₁.1 k₂.1 with hlt | heqk | hgt
      · exfalso
        have hlt_card :
            (Finset.univ.filter fun t : Fin m ↦ t.val < k₁.1.val ∧ mask O t = false).card <
              (Finset.univ.filter fun t : Fin m ↦ t.val < k₂.1.val ∧ mask O t = false).card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun t ht ↦ ?_, fun hEq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            exact ⟨lt_trans ht.1 (Fin.lt_def.mp hlt), ht.2⟩
          · have hmem : k₁.1 ∈ Finset.univ.filter fun t : Fin m ↦
                t.val < k₂.1.val ∧ mask O t = false :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Fin.lt_def.mp hlt, k₁.2⟩⟩
            rw [← hEq] at hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            omega
        omega
      · exact Subtype.ext heqk
      · exfalso
        have hlt_card :
            (Finset.univ.filter fun t : Fin m ↦ t.val < k₂.1.val ∧ mask O t = false).card <
              (Finset.univ.filter fun t : Fin m ↦ t.val < k₁.1.val ∧ mask O t = false).card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun t ht ↦ ?_, fun hEq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            exact ⟨lt_trans ht.1 (Fin.lt_def.mp hgt), ht.2⟩
          · have hmem : k₂.1 ∈ Finset.univ.filter fun t : Fin m ↦
                t.val < k₁.1.val ∧ mask O t = false :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Fin.lt_def.mp hgt, k₂.2⟩⟩
            rw [← hEq] at hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            omega
        omega
    · rw [Fintype.card_subtype, Fintype.card_fin, hcard_wild]

/-- The `fill(mask(O), b)` operation of Algorithm 3 (`main.tex:480, 485`): sets forced positions
to `1` (`true`) and fills wildcard positions in order with `b_{k - rank(mask, k)}`. -/
@[expose]
noncomputable def fill {n σ m : ℕ} (O : OutMatrix n σ m) (b : Fin (m - σ) → Bool) : Fin m → Bool :=
  fun k ↦
    if hk : mask O k = true then
      true
    else
      b (wildcardIndexEquiv O ⟨k, Bool.eq_false_iff.mpr hk⟩)

/-- Value of `fill O b` at a forced mask position (`mask O k = true`) is always `true`. -/
theorem fill_of_mask_true {n σ m : ℕ} (O : OutMatrix n σ m) (b : Fin (m - σ) → Bool)
    {k : Fin m} (hk : mask O k = true) :
    fill O b k = true := by
  simp [fill, hk]

/-- Value of `fill O b` at a wildcard mask position (`mask O k = false`) is
`b (wildcardIndexEquiv O ⟨k, hk⟩)`. -/
theorem fill_of_mask_false {n σ m : ℕ} (O : OutMatrix n σ m) (b : Fin (m - σ) → Bool)
    {k : Fin m} (hk : mask O k = false) :
    fill O b k = b (wildcardIndexEquiv O ⟨k, hk⟩) := by
  have hnt : mask O k ≠ true := by rw [hk]; exact Bool.false_ne_true
  simp only [fill, hnt, Bool.false_eq_true, ↓reduceDIte]

theorem bitNorm_fill {n σ m : ℕ} (O : OutMatrix n σ m) (b : Fin (m - σ) → Bool) :
    bitNorm (fill O b) = σ + bitNorm b := by
  set Sforced : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ mask O k = true
  set Swild : Finset (Fin m) :=
    Finset.univ.filter fun k : Fin m ↦ mask O k = false ∧ fill O b k = true
  have hunion :
      (Finset.univ.filter fun k : Fin m ↦ fill O b k = true) = Sforced ∪ Swild := by
    ext k
    simp only [Sforced, Swild, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hk : mask O k = true
    · simp [fill, hk]
    · simp [hk]
  have hdisj : Disjoint Sforced Swild := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Sforced, Swild, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact Bool.false_ne_true h2.1.symm
  rw [bitNorm_eq_card_of_iff (S := Sforced ∪ Swild) (fun k ↦ by
    have := Finset.ext_iff.mp hunion k
    simpa using this), Finset.card_union_of_disjoint hdisj]
  congr 1
  · rw [← bitNorm_mask O]
    exact (bitNorm_eq_card_of_iff (S := Sforced) (fun k ↦ by simp [Sforced])).symm
  · rw [bitNorm_eq_card_of_iff (S := Finset.univ.filter fun idx : Fin (m - σ) ↦ b idx = true)
      (fun _ ↦ by simp)]
    refine Finset.card_bij
      (fun k hk ↦ wildcardIndexEquiv O ⟨k, (Finset.mem_filter.mp hk).2.1⟩) ?_ ?_ ?_
    · intro k hk
      simp only [Swild, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hnt : mask O k ≠ true := by rw [hk.1]; exact Bool.false_ne_true
      simpa [fill, hnt] using hk.2
    · intro k₁ hk₁ k₂ hk₂ heq
      exact congrArg Subtype.val ((wildcardIndexEquiv O).injective heq)
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      set k := (wildcardIndexEquiv O).symm idx
      refine ⟨k.1, ?_, ?_⟩
      · simp only [Swild, Finset.mem_filter, Finset.mem_univ, true_and]
        have hnt : mask O k.1 ≠ true := by rw [k.2]; exact Bool.false_ne_true
        refine ⟨k.2, ?_⟩
        simp only [fill, hnt, Bool.false_eq_true, ↓reduceDIte]
        have happly : wildcardIndexEquiv O ⟨k.1, k.2⟩ = idx :=
          (wildcardIndexEquiv O).apply_symm_apply idx
        rwa [happly]
      · exact (wildcardIndexEquiv O).apply_symm_apply idx

theorem fill_colStart {n σ m : ℕ} (O : OutMatrix n σ m) (b : Fin (m - σ) → Bool) (j : Fin σ) :
    fill O b (O.colStart j) = true := by
  have hmask : mask O (O.colStart j) = true := by
    simp [mask]
  simp [fill, hmask]

/-- **Algorithm 3 (`sample_I`, `main.tex:481-487`)**: shuffles `1^{n - σ - 1} 0^{m - n + 1}`
and fills it into the wildcard positions of `mask O`. -/
@[expose]
noncomputable def sampleI {n σ m : ℕ} (O : OutMatrix n σ m) (hσ : σ ≤ n - 1) (hm : n - 1 ≤ m) :
    PMF (ValidInVec O) :=
  (shuffleVec (m - σ) (n - σ - 1)).map fun b ↦
    if hb : bitNorm b = n - σ - 1 then
      ⟨⟨fill O b, by rw [bitNorm_fill, hb]; omega⟩, fill_colStart O b⟩
    else
      Classical.choice (nonempty_validInVec O hσ hm)

/-- Mapping a function over `sampleI O hσ hm` factors through `shuffleVec (m - σ) (n - σ - 1)`. -/
theorem sampleI_map {β : Type*} {n σ m : ℕ} (O : OutMatrix n σ m)
    (hσ : σ ≤ n - 1) (hm : n - 1 ≤ m) (f : ValidInVec O → β) :
    (sampleI O hσ hm).map f =
      (shuffleVec (m - σ) (n - σ - 1)).map fun b ↦
        if hb : bitNorm b = n - σ - 1 then
          f ⟨⟨fill O b, by rw [bitNorm_fill, hb]; omega⟩, fill_colStart O b⟩
        else
          f (Classical.choice (nonempty_validInVec O hσ hm)) := by
  unfold sampleI
  rw [PMF.map_comp]
  congr 1
  funext b
  dsimp only [Function.comp_def]
  split_ifs <;> rfl

/-- Algorithm 3 (`sample_I`) generates uniformly distributed vectors in `\mathcal{I}_O`. -/
theorem sampleI_eq_uniform {n σ m : ℕ} (O : OutMatrix n σ m) (hσ : σ ≤ n - 1) (hm : n - 1 ≤ m) :
    have : Nonempty (ValidInVec O) := nonempty_validInVec O hσ hm
    sampleI O hσ hm = uniformOfFintype (ValidInVec O) := by
  classical
  have : Nonempty (ValidInVec O) := nonempty_validInVec O hσ hm
  have hle : n - σ - 1 ≤ m - σ := by omega
  ext I
  rw [sampleI, shuffleVec_eq_uniform hle, PMF.map_apply, uniformOfFintype_apply,
    card_validInVec O hσ]
  -- Construct the unique preimage `b₀` of `I` under `fill O`.
  set b₀ : Fin (m - σ) → Bool := fun idx ↦ I.inVec.val ((wildcardIndexEquiv O).symm idx).1
  have hfill_b₀ : fill O b₀ = I.inVec.val := by
    funext k
    by_cases hk : mask O k = true
    · simp only [fill, hk, ↓reduceDIte]
      simp only [mask, decide_eq_true_eq] at hk
      rcases hk with ⟨j, rfl⟩
      exact (I.bit_colStart j).symm
    · simp only [fill, hk, Bool.false_eq_true, ↓reduceDIte, b₀, Equiv.symm_apply_apply]
  have hb₀_norm : bitNorm b₀ = n - σ - 1 := by
    have h1 := bitNorm_fill O b₀
    rw [hfill_b₀, I.inVec.norm_eq] at h1
    omega
  have hb₀_mem : b₀ ∈ bitVecWithNormFinset (m - σ) (n - σ - 1) := by
    simp [bitVecWithNormFinset, hb₀_norm]
  rw [tsum_eq_single b₀]
  · simp only [hb₀_norm, ↓reduceDIte, uniformOfFinset_apply, hb₀_mem,
      card_bitVecWithNormFinset]
    have hEq : (⟨⟨fill O b₀, by rw [bitNorm_fill, hb₀_norm]; omega⟩, fill_colStart O b₀⟩ :
        ValidInVec O) = I := ValidInVec.ext (InVec.ext hfill_b₀)
    simp [hEq]
  · intro b hb
    by_cases hmem : b ∈ bitVecWithNormFinset (m - σ) (n - σ - 1)
    · have hbnorm : bitNorm b = n - σ - 1 := (Finset.mem_filter.mp hmem).2
      simp only [hbnorm, ↓reduceDIte]
      split_ifs with hIeq
      · exfalso
        apply hb
        funext idx
        have hfill_eq : fill O b = I.inVec.val :=
          congrArg (fun v : ValidInVec O ↦ v.inVec.val) hIeq.symm
        set k := (wildcardIndexEquiv O).symm idx
        have hnt : mask O k.1 ≠ true := by rw [k.2]; exact Bool.false_ne_true
        have hk_eq := congrFun hfill_eq k.1
        simp only [fill, hnt, Bool.false_eq_true, ↓reduceDIte] at hk_eq
        have happly : wildcardIndexEquiv O ⟨k.1, k.2⟩ = idx :=
          (wildcardIndexEquiv O).apply_symm_apply idx
        rw [happly] at hk_eq
        exact hk_eq
      · rfl
    · simp [uniformOfFinset_apply, hmem]

/-! ## Algorithm 1 (`sample_D`, `main.tex:451-457`) and Lemma `lem: uniform` (`main.tex:606`) -/

/-- **Algorithm 1 (`sample_D`, `main.tex:451-457`)**: samples `O ~ sample_O(n, m, σ)`,
`I ~ sample_I(O)`, and builds `D = build_D(O, I)`. -/
@[expose]
noncomputable def sampleD (n m σ : ℕ) (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ) :
    PMF (WDFA n m σ) :=
  (sampleO n σ m (le_trans hσ hlo) hhi).bind fun O ↦
    (sampleI O hσ hlo).map fun I ↦ buildD ⟨O, I.inVec, I.bit_colStart⟩

/-- Pushing `sampleD` through a map `f` binds `sampleO` to `(sampleI O).map (f ∘ buildD)`. -/
theorem sampleD_map {β : Type*} (n m σ : ℕ) (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ)
    (f : WDFA n m σ → β) :
    (sampleD n m σ hσ hlo hhi).map f =
      (sampleO n σ m (le_trans hσ hlo) hhi).bind fun O ↦
        (sampleI O hσ hlo).map fun (I : ValidInVec O) ↦
          f (buildD ⟨O, I.inVec, I.bit_colStart⟩) := by
  unfold sampleD
  rw [PMF.map_bind]
  congr 1
  funext O
  rw [PMF.map_comp]
  rfl

/-- **Lemma (`lem: uniform`, `main.tex:606-612`)**: Algorithm 1 (`sample_D`) on input
`(n, m, σ)` satisfying the standing bounds `σ ≤ n - 1` and `n - 1 ≤ m ≤ nσ` generates
uniformly distributed WDFAs from `\mathcal{D}_{n, m, \sigma}`. -/
theorem sampleD_eq_uniform {n m σ : ℕ} (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ) :
    have : Nonempty (WDFA n m σ) := (nonempty_wdfa_iff n m σ).mpr ⟨hσ, hlo, hhi⟩
    sampleD n m σ hσ hlo hhi = uniformOfFintype (WDFA n m σ) := by
  have : Nonempty (WDFA n m σ) := (nonempty_wdfa_iff n m σ).mpr ⟨hσ, hlo, hhi⟩
  have : Nonempty (OutMatrix n σ m) := nonempty_outMatrix (le_trans hσ hlo) hhi
  ext D
  rw [sampleD, sampleO_eq_uniform (le_trans hσ hlo) hhi, PMF.bind_apply,
    uniformOfFintype_apply]
  set s := encode D
  have hbuild_iff : ∀ (O : OutMatrix n σ m) (I : ValidInVec O),
      D = buildD ⟨O, I.inVec, I.bit_colStart⟩ ↔
        O = s.outMat ∧ I.inVec = s.inVec := by
    intro O I
    rw [buildD_eq_decode]
    constructor
    · intro hD
      have hs : s = ⟨O, I.inVec, I.bit_colStart⟩ := by
        simpa [s, encode_decode] using congrArg encode hD
      exact ⟨(congrArg Signature.outMat hs).symm, (congrArg Signature.inVec hs).symm⟩
    · rintro ⟨hO, hI⟩
      have hs : (⟨O, I.inVec, I.bit_colStart⟩ : Signature n m σ) = s := Signature.ext hO hI
      rw [hs, decode_encode]
  rw [tsum_eq_single s.outMat]
  · rw [sampleI_eq_uniform s.outMat hσ hlo, PMF.map_apply]
    set I₀ : ValidInVec s.outMat := ⟨s.inVec, s.bit_colStart⟩
    rw [tsum_eq_single I₀]
    · have hmatch : D = buildD ⟨s.outMat, I₀.inVec, I₀.bit_colStart⟩ :=
        (hbuild_iff s.outMat I₀).mpr ⟨rfl, rfl⟩
      simp only [hmatch, ↓reduceIte, uniformOfFintype_apply, card_validInVec s.outMat hσ,
        card_wdfa_eq_mul hσ, Nat.cast_mul]
      rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    · intro I hI
      split_ifs with hmatch
      · exfalso
        exact hI (ValidInVec.ext ((hbuild_iff s.outMat I).mp hmatch).2)
      · rfl
  · intro O hO
    have hzero : ((sampleI O hσ hlo).map fun I ↦ buildD ⟨O, I.inVec, I.bit_colStart⟩) D = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun I ↦ ?_
      split_ifs with hmatch
      · exact False.elim (hO ((hbuild_iff O I).mp hmatch).1)
      · rfl
    rw [hzero, mul_zero]

end Papers.arxiv_2307_07267
