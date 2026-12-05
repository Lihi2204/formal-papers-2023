module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengfa Liu, Hongbo Li, "Large-Plaintext
   Functional Bootstrapping in FHE with Small Bootstrapping Keys", arXiv:2310.12441 (v1),
   https://arxiv.org/abs/2310.12441. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12441.BootMMPM

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired `BootMMPM` Subgaussian Variance-Proxy Theorems and Joint Witness

Repaired subgaussian variance-proxy theorems for the `BootMMPM` phase-accumulation loop, key
switching, and modulus switching (`Large-Plaintext.tex:1605-1656`, Theorem 2 and `\label{err:mod}`)
together with a concrete non-degenerate intended-domain joint non-vacuity witness for
`arXiv:2310.12441v1`. All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_12441.rgswCoeff`, `Papers.arxiv_2310_12441.rgswErrCoeff`,
  `Papers.arxiv_2310_12441.bootKeyRoundData`: canonical discrete coefficient tables for
  bootstrapping keys and lifted integer error vectors.
- `Papers.arxiv_2310_12441.hasSubgaussianMGF_bootMMPMAccumulateErrorPrefix`,
  `Papers.arxiv_2310_12441.hasSubgaussianMGF_bootMMPMPreModSwitchError`,
  `Papers.arxiv_2310_12441.hasSubgaussianMGF_bootMMPM_error`: subgaussian variance proxies
  after `k` accumulation rounds, prior to final modulus switching, and for the full `BootMMPM`
  scheme under the uniform `[-1 / 2, 1 / 2)` rounding-noise model.
- `Papers.arxiv_2310_12441.bootMMPM_theorem2_intended_domain_witness`: joint non-vacuity
  witness on a concrete product probability space with non-degenerate parameters and secret key.

## Source correspondence

- `Large-Plaintext.tex:1605-1656` (Theorem 2 and `\label{err:mod}`).

## Formalization Notes

- `Large-Plaintext.tex:1605-1618` (Theorem 2): see `Papers.arxiv_2310_12441.BootMMPM` for
  counterexamples (`counterexample_bootMMPM_tPrime_not_dvd_Q`,
  `counterexample_bootMMPM_deterministic_rounding_not_subgaussian`) when `t' ∤ Q` or under
  deterministic nearest-integer rounding, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_12441

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Key Round Coefficient Tables and Subgaussian Phase-Accumulation Proxies -/
private abbrev BootKeyRoundTable (N Q l_B : ℕ) : Type :=
  ((Fin (2 * l_B) → Fin 2 → Fin N → ZMod Q) × (Fin (2 * l_B) → Fin 2 → Fin N → ZMod Q)) ×
    ((Fin (2 * l_B) → Fin N → ℤ) × (Fin (2 * l_B) → Fin N → ℤ))

/-- Canonical coefficient table of an `RGSWCiphertext N Q l_B`. -/
noncomputable def rgswCoeff {N : ℕ} (hN : 0 < N) {Q l_B : ℕ}
    (C : RGSWCiphertext N Q l_B) : Fin (2 * l_B) → Fin 2 → Fin N → ZMod Q :=
  fun row col m ↦ negacyclicCoeff hN (C row col) m

theorem rgswCoeff_def {N : ℕ} (hN : 0 < N) {Q l_B : ℕ} (C : RGSWCiphertext N Q l_B) :
    rgswCoeff hN C = fun row col m ↦ negacyclicCoeff hN (C row col) m := by rfl

/-- Canonical coefficient table of a lifted `RGSW` error vector in `ℛ_N^{2 l_B}`. -/
noncomputable def rgswErrCoeff {N : ℕ} (hN : 0 < N) {l_B : ℕ}
    (e : Fin (2 * l_B) → NegacyclicIntRing N) : Fin (2 * l_B) → Fin N → ℤ :=
  fun row m ↦ negacyclicCoeff hN (e row) m

theorem rgswErrCoeff_def {N : ℕ} (hN : 0 < N) {l_B : ℕ}
    (e : Fin (2 * l_B) → NegacyclicIntRing N) :
    rgswErrCoeff hN e = fun row m ↦ negacyclicCoeff hN (e row) m := by rfl

/-- Discrete round-`idx` coefficient bundle of bootstrapping keys and their lifted errors. -/
noncomputable def bootKeyRoundData {N : ℕ} (hN : 0 < N) {Q l_B : ℕ}
    (bkPos bkNeg : RGSWCiphertext N Q l_B) (ePos eNeg : Fin (2 * l_B) → NegacyclicIntRing N) :
    ((Fin (2 * l_B) → Fin 2 → Fin N → ZMod Q) × (Fin (2 * l_B) → Fin 2 → Fin N → ZMod Q)) ×
      ((Fin (2 * l_B) → Fin N → ℤ) × (Fin (2 * l_B) → Fin N → ℤ)) :=
  ((rgswCoeff hN bkPos, rgswCoeff hN bkNeg), (rgswErrCoeff hN ePos, rgswErrCoeff hN eNeg))

theorem bootKeyRoundData_def {N : ℕ} (hN : 0 < N) {Q l_B : ℕ}
    (bkPos bkNeg : RGSWCiphertext N Q l_B) (ePos eNeg : Fin (2 * l_B) → NegacyclicIntRing N) :
    bootKeyRoundData hN bkPos bkNeg ePos eNeg =
      ((rgswCoeff hN bkPos, rgswCoeff hN bkNeg),
        (rgswErrCoeff hN ePos, rgswErrCoeff hN eNeg)) := by rfl

private lemma countable_zmod_local : ∀ Q : ℕ, Countable (ZMod Q)
  | 0 => by change Countable ℤ; infer_instance
  | _ + 1 => inferInstance

private noncomputable def rgswOfCoeff {N Q l_B : ℕ}
    (c : Fin (2 * l_B) → Fin 2 → Fin N → ZMod Q) : RGSWCiphertext N Q l_B :=
  Matrix.of fun row col ↦ ∑ m : Fin N, c row col m • (negacyclicGen (ZMod Q) N) ^ (m : ℕ)

private lemma rgswOfCoeff_rgswCoeff {N : ℕ} (hN : 0 < N) {Q l_B : ℕ}
    (C : RGSWCiphertext N Q l_B) : rgswOfCoeff (rgswCoeff hN C) = C := by
  ext row col; exact sum_negacyclicCoeff_smul_gen_pow hN (C row col)

private noncomputable def rgswErrOfCoeff {N l_B : ℕ}
    (c : Fin (2 * l_B) → Fin N → ℤ) : Fin (2 * l_B) → NegacyclicIntRing N :=
  fun row ↦ ∑ m : Fin N, c row m • (negacyclicGen ℤ N) ^ (m : ℕ)

private lemma rgswErrOfCoeff_rgswErrCoeff {N : ℕ} (hN : 0 < N) {l_B : ℕ}
    (e : Fin (2 * l_B) → NegacyclicIntRing N) : rgswErrOfCoeff (rgswErrCoeff hN e) = e := by
  funext row; exact sum_negacyclicCoeff_smul_gen_pow hN (e row)

private lemma bootMMPMAccumulatePrefix_congr {n N r B l_B Q : ℕ} (hN : 0 < N)
    {bkPos₁ bkPos₂ bkNeg₁ bkNeg₂ : Fin n → RGSWCiphertext N Q l_B}
    (a : Fin n → ZMod (2 * N * r)) (acc₀ : RLWEVec r N Q) (k : ℕ) (hk : k ≤ n)
    (hpos : ∀ j : Fin n, (j : ℕ) < k → bkPos₁ j = bkPos₂ j)
    (hneg : ∀ j : Fin n, (j : ℕ) < k → bkNeg₁ j = bkNeg₂ j) :
    bootMMPMAccumulatePrefix hN B l_B bkPos₁ bkNeg₁ a acc₀ k hk =
      bootMMPMAccumulatePrefix hN B l_B bkPos₂ bkNeg₂ a acc₀ k hk := by
  induction k with
  | zero => simp only [bootMMPMAccumulatePrefix_zero]
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    have hrec := ih hk' (fun j hj ↦ hpos j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hneg j (Nat.lt_succ_of_lt hj))
    rw [bootMMPMAccumulatePrefix_succ, bootMMPMAccumulatePrefix_succ]; dsimp only
    rw [hrec, hpos ⟨k, hk⟩ (Nat.lt_succ_self k), hneg ⟨k, hk⟩ (Nat.lt_succ_self k)]

private lemma bootMMPMAccumulateErrorPrefix_congr {n N r B l_B Q : ℕ} (hN : 0 < N)
    (s : Fin n → ℤ) {bkPos₁ bkPos₂ bkNeg₁ bkNeg₂ : Fin n → RGSWCiphertext N Q l_B}
    {ePos₁ ePos₂ eNeg₁ eNeg₂ : Fin n → Fin (2 * l_B) → NegacyclicIntRing N}
    (a : Fin n → ZMod (2 * N * r)) (acc₀ : RLWEVec r N Q) (k : ℕ) (hk : k ≤ n)
    (hpos : ∀ j : Fin n, (j : ℕ) < k → bkPos₁ j = bkPos₂ j)
    (hneg : ∀ j : Fin n, (j : ℕ) < k → bkNeg₁ j = bkNeg₂ j)
    (hepos : ∀ j : Fin n, (j : ℕ) < k → ePos₁ j = ePos₂ j)
    (heneg : ∀ j : Fin n, (j : ℕ) < k → eNeg₁ j = eNeg₂ j) :
    bootMMPMAccumulateErrorPrefix hN B l_B s bkPos₁ bkNeg₁ ePos₁ eNeg₁ a acc₀ k hk =
      bootMMPMAccumulateErrorPrefix hN B l_B s bkPos₂ bkNeg₂ ePos₂ eNeg₂ a acc₀ k hk := by
  induction k with
  | zero => simp only [bootMMPMAccumulateErrorPrefix_zero]
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    have hacc := bootMMPMAccumulatePrefix_congr hN (B := B) (a := a) (acc₀ := acc₀) k hk'
      (fun j hj ↦ hpos j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hneg j (Nat.lt_succ_of_lt hj))
    have herr := ih hk' (fun j hj ↦ hpos j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hneg j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hepos j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ heneg j (Nat.lt_succ_of_lt hj))
    rw [bootMMPMAccumulateErrorPrefix_succ, bootMMPMAccumulateErrorPrefix_succ]; dsimp only
    rw [hacc, herr, hepos ⟨k, hk⟩ (Nat.lt_succ_self k), heneg ⟨k, hk⟩ (Nat.lt_succ_self k)]

/-- Subgaussian variance proxy `4 * k * N * l_B * B^2 * σ_sq` after `k` rounds (`0 ≤ k ≤ n`) of
the `BootMMPM` phase-accumulation loop. -/
theorem hasSubgaussianMGF_bootMMPMAccumulateErrorPrefix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n N r B l_B Q : ℕ} (hN : 0 < N) (hB : 0 < B)
    (s : Fin n → ℤ) (hs : ∀ idx : Fin n, s idx = 1 ∨ s idx = 0 ∨ s idx = -1)
    {bkPos bkNeg : Fin n → Ω → RGSWCiphertext N Q l_B}
    {ePos eNeg : Fin n → Ω → Fin (2 * l_B) → NegacyclicIntRing N} {σ_sq : ℝ≥0}
    (hbk_meas : ∀ idx : Fin n, AEMeasurable
      (fun ω ↦ bootKeyRoundData hN (bkPos idx ω) (bkNeg idx ω) (ePos idx ω) (eNeg idx ω)) μ)
    (hbk_round_indep : iIndepFun (fun (idx : Fin n) ω ↦
      bootKeyRoundData hN (bkPos idx ω) (bkNeg idx ω) (ePos idx ω) (eNeg idx ω)) μ)
    (he_round_indep : ∀ idx : Fin n, iIndepFun (fun (p : Bool × Fin (2 * l_B) × Fin N) ω ↦
      ((negacyclicCoeff hN ((if p.1 then ePos idx ω else eNeg idx ω) p.2.1) p.2.2 : ℤ) : ℝ)) μ)
    (he_round_sub : ∀ (idx : Fin n) (p : Bool × Fin (2 * l_B) × Fin N), HasSubgaussianMGF
      (fun ω ↦ ((negacyclicCoeff hN
        ((if p.1 then ePos idx ω else eNeg idx ω) p.2.1) p.2.2 : ℤ) : ℝ)) σ_sq μ)
    (a : Fin n → ZMod (2 * N * r)) (acc₀ : RLWEVec r N Q) (k : ℕ) (hk : k ≤ n)
    (i : Fin r) (m : Fin N) :
    HasSubgaussianMGF (fun ω ↦ ((negacyclicCoeff hN
      (bootMMPMAccumulateErrorPrefix hN B l_B s (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω)
        (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω) a acc₀ k hk i) m : ℤ) : ℝ))
      (4 * k * N * l_B * B ^ 2 * σ_sq) μ := by
  have : Countable (ZMod Q) := countable_zmod_local Q
  have : Countable (BootKeyRoundTable N Q l_B) := inferInstance
  have : MeasurableSingletonClass (BootKeyRoundTable N Q l_B) := inferInstance
  induction k generalizing i m with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    let idx : Fin n := ⟨k, hk⟩
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k
    let T : Finset (Fin n) := {idx}
    have hdisj : Disjoint S T := by rw [Finset.disjoint_singleton_right]; simp [S, idx]
    let rd : Fin n → Ω → BootKeyRoundTable N Q l_B := fun j ω ↦
      bootKeyRoundData hN (bkPos j ω) (bkNeg j ω) (ePos j ω) (eNeg j ω)
    have hind_ST := hbk_round_indep.indepFun_finset₀ S T hdisj hbk_meas
    let bkPosS := fun (w : ∀ _ : S, BootKeyRoundTable N Q l_B) (j : Fin n) ↦
      if hj : j ∈ S then rgswOfCoeff (w ⟨j, hj⟩).1.1 else 0
    let bkNegS := fun (w : ∀ _ : S, BootKeyRoundTable N Q l_B) (j : Fin n) ↦
      if hj : j ∈ S then rgswOfCoeff (w ⟨j, hj⟩).1.2 else 0
    let ePosS := fun (w : ∀ _ : S, BootKeyRoundTable N Q l_B) (j : Fin n) ↦
      if hj : j ∈ S then rgswErrOfCoeff (w ⟨j, hj⟩).2.1 else 0
    let eNegS := fun (w : ∀ _ : S, BootKeyRoundTable N Q l_B) (j : Fin n) ↦
      if hj : j ∈ S then rgswErrOfCoeff (w ⟨j, hj⟩).2.2 else 0
    let accDet := fun w ↦ bootMMPMAccumulatePrefix hN B l_B (bkPosS w) (bkNegS w) a acc₀ k hk'
    let errDet := fun w ↦ bootMMPMAccumulateErrorPrefix hN B l_B s (bkPosS w) (bkNegS w)
      (ePosS w) (eNegS w) a acc₀ k hk'
    let leftDet := fun w ↦
      let c₀ := accDet w
      let c₁ := rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (-a idx).val) c₀
      let cneg₁ := rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (a idx).val) c₀
      let E₀ := errDet w
      let E₁ := (stdBootRingMatrix ℤ N r ^ (-a idx).val).mulVec E₀
      let Eneg₁ := (stdBootRingMatrix ℤ N r ^ (a idx).val).mulVec E₀
      ((rlweVecCoeff hN c₁, rlweVecCoeff hN c₀, rlweVecCoeff hN cneg₁),
        (fun j u ↦ negacyclicCoeff hN (E₁ j) u,
          fun j u ↦ negacyclicCoeff hN (E₀ j) u,
          fun j u ↦ negacyclicCoeff hN (Eneg₁ j) u))
    let rightDet := fun (wT : ∀ _ : T, BootKeyRoundTable N Q l_B)
        (p : Bool × Fin (2 * l_B) × Fin N) ↦
      let d := wT ⟨idx, Finset.mem_singleton_self idx⟩
      (((if p.1 then d.2.1 else d.2.2) p.2.1 p.2.2 : ℤ) : ℝ)
    have hacc_eq : ∀ ω : Ω, bootMMPMAccumulatePrefix hN B l_B (fun j ↦ bkPos j ω)
        (fun j ↦ bkNeg j ω) a acc₀ k hk' = accDet (fun j : S ↦ rd j.1 ω) := fun ω ↦
      bootMMPMAccumulatePrefix_congr hN a acc₀ k hk'
        (fun j hj ↦ by
          have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          simp [bkPosS, hm, rd, bootKeyRoundData_def, rgswOfCoeff_rgswCoeff])
        (fun j hj ↦ by
          have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          simp [bkNegS, hm, rd, bootKeyRoundData_def, rgswOfCoeff_rgswCoeff])
    have herr_eq : ∀ ω : Ω, bootMMPMAccumulateErrorPrefix hN B l_B s (fun j ↦ bkPos j ω)
        (fun j ↦ bkNeg j ω) (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω) a acc₀ k hk' =
        errDet (fun j : S ↦ rd j.1 ω) := fun ω ↦
      bootMMPMAccumulateErrorPrefix_congr hN s a acc₀ k hk'
        (fun j hj ↦ by
          have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          simp [bkPosS, hm, rd, bootKeyRoundData_def, rgswOfCoeff_rgswCoeff])
        (fun j hj ↦ by
          have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          simp [bkNegS, hm, rd, bootKeyRoundData_def, rgswOfCoeff_rgswCoeff])
        (fun j hj ↦ by
          have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          simp [ePosS, hm, rd, bootKeyRoundData_def, rgswErrOfCoeff_rgswErrCoeff])
        (fun j hj ↦ by
          have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          simp [eNegS, hm, rd, bootKeyRoundData_def, rgswErrOfCoeff_rgswErrCoeff])
    have hwS_meas : AEMeasurable (fun ω (j : S) ↦ rd j.1 ω) μ :=
      AEMeasurable.of_eval fun j ↦ hbk_meas j.1
    have hcount_S : Countable (∀ _ : S, BootKeyRoundTable N Q l_B) := inferInstance
    have hdisc_S : DiscreteMeasurableSpace (∀ _ : S, BootKeyRoundTable N Q l_B) :=
      @MeasurableSingletonClass.toDiscreteMeasurableSpace _ _ _ hcount_S
    have hcount_T : Countable (∀ _ : T, BootKeyRoundTable N Q l_B) := inferInstance
    have hdisc_T : DiscreteMeasurableSpace (∀ _ : T, BootKeyRoundTable N Q l_B) :=
      @MeasurableSingletonClass.toDiscreteMeasurableSpace _ _ _ hcount_T
    have hc_meas : AEMeasurable (fun ω ↦
        let c₀ := bootMMPMAccumulatePrefix hN B l_B (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω)
          a acc₀ k hk'
        (rlweVecCoeff hN (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (-a idx).val) c₀),
          rlweVecCoeff hN c₀,
          rlweVecCoeff hN
            (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (a idx).val) c₀))) μ := by
      refine ((Measurable.of_discrete (f := fun w ↦ (leftDet w).1)).comp_aemeasurable
        hwS_meas).congr (ae_of_all _ fun ω ↦ ?_)
      change (leftDet (fun j : S ↦ rd j.1 ω)).1 = _
      dsimp only [leftDet]; rw [hacc_eq ω]
    have hindep_step : IndepFun
        (fun ω ↦
          let c₀ := bootMMPMAccumulatePrefix hN B l_B (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω)
            a acc₀ k hk'
          let E₀ := bootMMPMAccumulateErrorPrefix hN B l_B s (fun j ↦ bkPos j ω)
            (fun j ↦ bkNeg j ω) (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω) a acc₀ k hk'
          ((rlweVecCoeff hN (rlweVecMulPlainMatrix
              (stdBootRingMatrix (ZMod Q) N r ^ (-a idx).val) c₀),
            rlweVecCoeff hN c₀,
            rlweVecCoeff hN (rlweVecMulPlainMatrix
              (stdBootRingMatrix (ZMod Q) N r ^ (a idx).val) c₀)),
            (fun j u ↦ negacyclicCoeff hN
                (((stdBootRingMatrix ℤ N r ^ (-a idx).val).mulVec E₀) j) u,
              fun j u ↦ negacyclicCoeff hN (E₀ j) u,
              fun j u ↦ negacyclicCoeff hN
                (((stdBootRingMatrix ℤ N r ^ (a idx).val).mulVec E₀) j) u)))
        (fun ω (p : Bool × Fin (2 * l_B) × Fin N) ↦
          ((negacyclicCoeff hN
            ((if p.1 then ePos idx ω else eNeg idx ω) p.2.1) p.2.2 : ℤ) : ℝ)) μ := by
      convert hind_ST.comp (Measurable.of_discrete (f := leftDet))
        (Measurable.of_discrete (f := rightDet)) using 1
      · funext ω; dsimp only [Function.comp_apply, leftDet]; rw [hacc_eq ω, herr_eq ω]
      · funext ω p; dsimp only [Function.comp_apply, rightDet, rd, bootKeyRoundData_def,
          rgswErrCoeff_def]; split_ifs <;> rfl
    have hstep := hasSubgaussianMGF_rlweVecCMuxError hN hB (hs idx) hc_meas
      (hasSubgaussianMGF_stdBootRingMatrix_pow_mulVec hN (-a idx).val (ih hk')) (ih hk')
      (hasSubgaussianMGF_stdBootRingMatrix_pow_mulVec hN (a idx).val (ih hk'))
      (he_round_indep idx) (he_round_sub idx) hindep_step i m
    rw [show 4 * (k : ℝ≥0) * N * l_B * B ^ 2 * σ_sq + 4 * N * l_B * B ^ 2 * σ_sq =
        4 * ((k + 1 : ℕ) : ℝ≥0) * N * l_B * B ^ 2 * σ_sq by ext; push_cast; ring] at hstep
    exact hstep.congr (ae_of_all _ fun ω ↦ by
      dsimp only
      rw [bootMMPMAccumulateErrorPrefix_succ])

/-- Repaired pre-modulus-switch Theorem 2 variance proxy: `bootMMPMPreModSwitchError` is
subgaussian with variance proxy `4 * n * N * l_B * B^2 * σ_sq + N * l_KS * σ_KS_sq`. -/
theorem hasSubgaussianMGF_bootMMPMPreModSwitchError {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n N r q Q B l_B B_KS l_KS t' : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hB : 0 < B) (hB_KS : 0 < B_KS)
    (s : Fin n → ℤ) (hs : ∀ idx : Fin n, s idx = 1 ∨ s idx = 0 ∨ s idx = -1)
    (vTest : Fin r → NegacyclicModRing N t')
    {bkPos bkNeg : Fin n → Ω → RGSWCiphertext N Q l_B}
    {ePos eNeg : Fin n → Ω → Fin (2 * l_B) → NegacyclicIntRing N}
    {eKS : Fin N → Fin l_KS → Fin B_KS → Ω → ℤ} {σ_sq σ_KS_sq : ℝ≥0}
    (hbk_meas : ∀ idx : Fin n, AEMeasurable
      (fun ω ↦ bootKeyRoundData hN (bkPos idx ω) (bkNeg idx ω) (ePos idx ω) (eNeg idx ω)) μ)
    (hbk_round_indep : iIndepFun (fun (idx : Fin n) ω ↦
      bootKeyRoundData hN (bkPos idx ω) (bkNeg idx ω) (ePos idx ω) (eNeg idx ω)) μ)
    (he_round_indep : ∀ idx : Fin n, iIndepFun (fun (p : Bool × Fin (2 * l_B) × Fin N) ω ↦
      ((negacyclicCoeff hN ((if p.1 then ePos idx ω else eNeg idx ω) p.2.1) p.2.2 : ℤ) : ℝ)) μ)
    (he_round_sub : ∀ (idx : Fin n) (p : Bool × Fin (2 * l_B) × Fin N), HasSubgaussianMGF
      (fun ω ↦ ((negacyclicCoeff hN
        ((if p.1 then ePos idx ω else eNeg idx ω) p.2.1) p.2.2 : ℤ) : ℝ)) σ_sq μ)
    (heKS_indep : iIndepFun (fun (p : Fin N × Fin l_KS × Fin B_KS) ω ↦
      eKS p.1 p.2.1 p.2.2 ω) μ)
    (heKS_sub : ∀ p : Fin N × Fin l_KS × Fin B_KS,
      HasSubgaussianMGF (fun ω ↦ (eKS p.1 p.2.1 p.2.2 ω : ℝ)) σ_KS_sq μ)
    (hKS_indep_bk : IndepFun
      (fun ω (idx : Fin n) ↦
        bootKeyRoundData hN (bkPos idx ω) (bkNeg idx ω) (ePos idx ω) (eNeg idx ω))
      (fun ω (p : Fin N × Fin l_KS × Fin B_KS) ↦ eKS p.1 p.2.1 p.2.2 ω) μ)
    (ct : LWECiphertext n q) :
    HasSubgaussianMGF (fun ω ↦
      (bootMMPMPreModSwitchError hN hr q Q B l_B B_KS l_KS hB_KS s vTest
        (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω) (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω)
        (fun i j v ↦ eKS i j v ω) ct : ℝ))
      (4 * n * N * l_B * B ^ 2 * σ_sq + N * l_KS * σ_KS_sq) μ := by
  have : Countable (ZMod Q) := countable_zmod_local Q
  have : Countable (BootKeyRoundTable N Q l_B) := inferInstance
  have : MeasurableSingletonClass (BootKeyRoundTable N Q l_B) := inferInstance
  let ctMS := bootMMPMModSwitchIn q N r ct
  let acc₀ := bootMMPMInitAcc hN Q vTest ctMS.2
  have he_acc : HasSubgaussianMGF (fun ω ↦ ((negacyclicCoeff hN (bootMMPMAccumulateError hN B l_B s
      (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω) (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω)
      ctMS.1 acc₀ ⟨0, hr⟩) ⟨0, hN⟩ : ℤ) : ℝ)) (4 * n * N * l_B * B ^ 2 * σ_sq) μ := by
    simpa only [bootMMPMAccumulateError_def] using
      hasSubgaussianMGF_bootMMPMAccumulateErrorPrefix hN hB s hs hbk_meas hbk_round_indep
        he_round_indep he_round_sub ctMS.1 acc₀ n le_rfl ⟨0, hr⟩ ⟨0, hN⟩
  let pairDet : (Fin n → BootKeyRoundTable N Q l_B) → ℤ × LWECiphertext N Q := fun w ↦
    let bp := fun j ↦ rgswOfCoeff (w j).1.1; let bn := fun j ↦ rgswOfCoeff (w j).1.2
    let ep := fun j ↦ rgswErrOfCoeff (w j).2.1; let en := fun j ↦ rgswErrOfCoeff (w j).2.2
    (negacyclicCoeff hN (bootMMPMAccumulateError hN B l_B s bp bn ep en ctMS.1 acc₀ ⟨0, hr⟩)
      ⟨0, hN⟩,
      bootMMPMSampleExtract hN hr (bootMMPMAccumulate hN B l_B bp bn ctMS.1 acc₀))
  have hpair_eq : ∀ ω : Ω, pairDet (fun j ↦
      bootKeyRoundData hN (bkPos j ω) (bkNeg j ω) (ePos j ω) (eNeg j ω)) =
      (negacyclicCoeff hN (bootMMPMAccumulateError hN B l_B s (fun j ↦ bkPos j ω)
          (fun j ↦ bkNeg j ω) (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω) ctMS.1 acc₀ ⟨0, hr⟩) ⟨0, hN⟩,
        bootMMPMSampleExtract hN hr (bootMMPMAccumulate hN B l_B (fun j ↦ bkPos j ω)
          (fun j ↦ bkNeg j ω) ctMS.1 acc₀)) := fun ω ↦ by
    dsimp only [pairDet, bootKeyRoundData_def]
    simp only [bootMMPMAccumulateError_def, bootMMPMAccumulate_def]
    exact Prod.ext
      (congrArg (fun x ↦ negacyclicCoeff hN x ⟨0, hN⟩) (congrFun
        (bootMMPMAccumulateErrorPrefix_congr hN (B := B) s ctMS.1 acc₀ n le_rfl
          (fun j _ ↦ rgswOfCoeff_rgswCoeff hN (bkPos j ω))
          (fun j _ ↦ rgswOfCoeff_rgswCoeff hN (bkNeg j ω))
          (fun j _ ↦ rgswErrOfCoeff_rgswErrCoeff hN (ePos j ω))
          (fun j _ ↦ rgswErrOfCoeff_rgswErrCoeff hN (eNeg j ω))) ⟨0, hr⟩))
      (congrArg (bootMMPMSampleExtract hN hr)
        (bootMMPMAccumulatePrefix_congr hN (B := B) ctMS.1 acc₀ n le_rfl
          (fun j _ ↦ rgswOfCoeff_rgswCoeff hN (bkPos j ω))
          (fun j _ ↦ rgswOfCoeff_rgswCoeff hN (bkNeg j ω))))
  have hcount_all : Countable (Fin n → BootKeyRoundTable N Q l_B) := inferInstance
  have hdisc_all : DiscreteMeasurableSpace (Fin n → BootKeyRoundTable N Q l_B) :=
    @MeasurableSingletonClass.toDiscreteMeasurableSpace _ _ _ hcount_all
  have hct_meas : AEMeasurable (fun ω ↦ bootMMPMSampleExtract hN hr (bootMMPMAccumulate hN B l_B
      (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω) ctMS.1 acc₀)) μ := by
    refine ((Measurable.of_discrete (f := fun w ↦ (pairDet w).2)).comp_aemeasurable
      (AEMeasurable.of_eval hbk_meas)).congr (ae_of_all _ fun ω ↦ ?_)
    change (pairDet (fun j ↦
      bootKeyRoundData hN (bkPos j ω) (bkNeg j ω) (ePos j ω) (eNeg j ω))).2 = _
    rw [hpair_eq ω]
  have hindep_ks : IndepFun
      (fun ω ↦ (negacyclicCoeff hN (bootMMPMAccumulateError hN B l_B s (fun j ↦ bkPos j ω)
          (fun j ↦ bkNeg j ω) (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω) ctMS.1 acc₀ ⟨0, hr⟩) ⟨0, hN⟩,
        bootMMPMSampleExtract hN hr (bootMMPMAccumulate hN B l_B (fun j ↦ bkPos j ω)
          (fun j ↦ bkNeg j ω) ctMS.1 acc₀)))
      (fun ω (p : Fin N × Fin l_KS × Fin B_KS) ↦ eKS p.1 p.2.1 p.2.2 ω) μ := by
    refine (hKS_indep_bk.comp (Measurable.of_discrete (f := pairDet)) measurable_id).congr
      (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
    exact hpair_eq ω
  have hmain := hasSubgaussianMGF_lweKeySwitch_error hB_KS hct_meas he_acc
    (heKS_indep.comp (fun (_ : Fin N × Fin l_KS × Fin B_KS) (x : ℤ) ↦ x) fun _ ↦ measurable_id)
    heKS_sub hindep_ks
  refine hmain.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [bootMMPMPreModSwitchError_def]

/-- Full repaired Theorem 2: under valid bootstrapping and key-switching keys with independent
`σ_sq`- and `σ_KS_sq`-subgaussian errors, `t' ∣ Q`, `t' ∣ q`, decryptability of the input after
`ModulusSwitch_{q → 2Nr}`, and independent uniform `[-1 / 2, 1 / 2)` modulus-switch rounding noise
`Ub, Ua`, `bootMMPMPreModSwitch` encrypts `f m` with lifted error `ePre` and the randomized
post-`ModulusSwitch_{Q → q}` error `(q / Q) * ePre + (Ub - ∑ i, s i * Ua i)` is subgaussian with
variance proxy `4 * n * N * l_B * B^2 * (q / Q)^2 * σ_sq + N * l_KS * (q / Q)^2 * σ_KS_sq +
(‖s‖_2^2 + 1) / 12`. -/
theorem hasSubgaussianMGF_bootMMPM_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n N r q Q B l_B B_KS l_KS t t' : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hq : 0 < q) (hQ : 0 < Q) (hB : 0 < B) (hB_KS : 0 < B_KS)
    (hlen_B : Q ≤ B ^ l_B) (hlen_KS : Q ≤ B_KS ^ l_KS) (ht' : 0 < t')
    (hdvd_q : t' ∣ q) (hdvd_Q : t' ∣ Q) {f : ZMod t → ZMod t'}
    {f' : ZMod (2 * N * r) → ZMod t'} (hf_ext : IsNegacyclicExtension f f')
    (z : NegacyclicModRing N Q) (s : Fin n → ℤ)
    (hs : ∀ idx : Fin n, s idx = 1 ∨ s idx = 0 ∨ s idx = -1)
    {bkPos bkNeg : Fin n → Ω → RGSWCiphertext N Q l_B}
    {ePos eNeg : Fin n → Ω → Fin (2 * l_B) → NegacyclicIntRing N}
    {ksk : Fin N → Fin l_KS → Fin B_KS → Ω → LWECiphertext n Q}
    {eKS : Fin N → Fin l_KS → Fin B_KS → Ω → ℤ} {σ_sq σ_KS_sq : ℝ≥0}
    (hbkPos : ∀ ω (idx : Fin n), IsRGSWEncryption B l_B z (bkPos idx ω)
      (posPartTernary (s idx) : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (ePos idx ω row)))
    (hbkNeg : ∀ ω (idx : Fin n), IsRGSWEncryption B l_B z (bkNeg idx ω)
      (negPartTernary (s idx) : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (eNeg idx ω row)))
    (hksk : ∀ ω i j v, lwePhase (fun u ↦ (s u : ZMod Q)) (ksk i j v ω) =
      (v.val : ZMod Q) * (B_KS : ZMod Q) ^ (j : ℕ) * negacyclicCoeff hN z i +
        (eKS i j v ω : ZMod Q))
    (hbk_meas : ∀ idx : Fin n, AEMeasurable
      (fun ω ↦ bootKeyRoundData hN (bkPos idx ω) (bkNeg idx ω) (ePos idx ω) (eNeg idx ω)) μ)
    (hbk_round_indep : iIndepFun (fun (idx : Fin n) ω ↦
      bootKeyRoundData hN (bkPos idx ω) (bkNeg idx ω) (ePos idx ω) (eNeg idx ω)) μ)
    (he_round_indep : ∀ idx : Fin n, iIndepFun (fun (p : Bool × Fin (2 * l_B) × Fin N) ω ↦
      ((negacyclicCoeff hN ((if p.1 then ePos idx ω else eNeg idx ω) p.2.1) p.2.2 : ℤ) : ℝ)) μ)
    (he_round_sub : ∀ (idx : Fin n) (p : Bool × Fin (2 * l_B) × Fin N), HasSubgaussianMGF
      (fun ω ↦ ((negacyclicCoeff hN
        ((if p.1 then ePos idx ω else eNeg idx ω) p.2.1) p.2.2 : ℤ) : ℝ)) σ_sq μ)
    (heKS_indep : iIndepFun (fun (p : Fin N × Fin l_KS × Fin B_KS) ω ↦
      eKS p.1 p.2.1 p.2.2 ω) μ)
    (heKS_sub : ∀ p : Fin N × Fin l_KS × Fin B_KS,
      HasSubgaussianMGF (fun ω ↦ (eKS p.1 p.2.1 p.2.2 ω : ℝ)) σ_KS_sq μ)
    (hKS_indep_bk : IndepFun
      (fun ω (idx : Fin n) ↦
        bootKeyRoundData hN (bkPos idx ω) (bkNeg idx ω) (ePos idx ω) (eNeg idx ω))
      (fun ω (p : Fin N × Fin l_KS × Fin B_KS) ↦ eKS p.1 p.2.1 p.2.2 ω) μ)
    {Ub : Ω → ℝ} {Ua : Fin n → Ω → ℝ}
    (hUb : MeasureTheory.pdf.IsUniform Ub (Set.Ico (-1 / 2 : ℝ) (1 / 2)) μ)
    (hUa : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (Ua i) (Set.Ico (-1 / 2 : ℝ) (1 / 2)) μ)
    (hU_indep : iIndepFun (fun o : Option (Fin n) ↦ Option.elim o Ub Ua) μ)
    (ct : LWECiphertext n q)
    (hpre_indep_U : IndepFun
      (fun ω ↦ (bootMMPMPreModSwitchError hN hr q Q B l_B B_KS l_KS hB_KS s
          (stdTestRingVec (ZMod t') N r f') (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω)
          (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω) (fun i j v ↦ eKS i j v ω) ct : ℝ))
      (fun ω (o : Option (Fin n)) ↦ Option.elim o (Ub ω) (fun i ↦ Ua i ω)) μ)
    (m : ZMod t)
    (hdec : IsDecryptableLWE t (fun u ↦ (s u : ZMod (2 * N * r)))
      (bootMMPMModSwitchIn q N r ct) m) :
    let vTest := stdTestRingVec (ZMod t') N r f'
    let ePre := fun ω ↦ bootMMPMPreModSwitchError hN hr q Q B l_B B_KS l_KS hB_KS s vTest
      (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω) (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω)
      (fun i j v ↦ eKS i j v ω) ct
    (∀ ω, IsLWEEncryption t' (fun u ↦ (s u : ZMod Q))
        (bootMMPMPreModSwitch hN hr q Q B l_B B_KS l_KS vTest
          (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω) (fun i j v ↦ ksk i j v ω) ct)
        (f m) (ePre ω)) ∧
      (∀ ω, ∃ eDet : ℤ,
        IsLWEEncryption t' (fun u ↦ (s u : ZMod q))
          (bootMMPM hN hr q Q B l_B B_KS l_KS vTest
            (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω) (fun i j v ↦ ksk i j v ω) ct)
          (f m) eDet ∧
        |(eDet : ℝ)| ≤ ((q : ℝ) / (Q : ℝ)) * |(ePre ω : ℝ)| +
          (1 + ∑ i : Fin n, |(s i : ℝ)|) / 2) ∧
      HasSubgaussianMGF (fun ω ↦
        ((q : ℝ) / (Q : ℝ)) * (ePre ω : ℝ) + (Ub ω - ∑ i : Fin n, (s i : ℝ) * Ua i ω))
        (4 * n * N * l_B * B ^ 2 * ((q : ℝ≥0) / (Q : ℝ≥0)) ^ 2 * σ_sq +
          N * l_KS * ((q : ℝ≥0) / (Q : ℝ≥0)) ^ 2 * σ_KS_sq +
          ((∑ i : Fin n, (s i).natAbs ^ 2 : ℕ) + 1 : ℝ≥0) / 12) μ := by
  dsimp only
  have hpre_enc : ∀ ω, IsLWEEncryption t' (fun u ↦ (s u : ZMod Q))
      (bootMMPMPreModSwitch hN hr q Q B l_B B_KS l_KS (stdTestRingVec (ZMod t') N r f')
        (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω) (fun i j v ↦ ksk i j v ω) ct) (f m)
      (bootMMPMPreModSwitchError hN hr q Q B l_B B_KS l_KS hB_KS s
        (stdTestRingVec (ZMod t') N r f') (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω)
        (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω) (fun i j v ↦ eKS i j v ω) ct) := fun ω ↦
    isLWEEncryption_bootMMPMPreModSwitch hN hr hB hB_KS hQ hlen_B hlen_KS ht' hdvd_Q hf_ext z s hs
      (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω) (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω) (hbkPos ω)
      (hbkNeg ω) (fun i j v ↦ ksk i j v ω) (fun i j v ↦ eKS i j v ω) (hksk ω) ct m hdec
  refine ⟨hpre_enc, fun ω ↦ ?_, ?_⟩
  · rcases exists_isLWEEncryption_modulusSwitch hQ hq ht' hdvd_Q hdvd_q s _ (f m) _ (hpre_enc ω)
      with ⟨eDet, heDet, _, hle⟩
    exact ⟨eDet, by rw [bootMMPM_def]; exact heDet, hle⟩
  · have hpre_sub := hasSubgaussianMGF_bootMMPMPreModSwitchError hN hr hB hB_KS s hs
      (stdTestRingVec (ZMod t') N r f') hbk_meas hbk_round_indep he_round_indep he_round_sub
      heKS_indep heKS_sub hKS_indep_bk ct
    have hms_sub := hasSubgaussianMGF_modulusSwitch_error (q := q) (Q := Q) s hpre_sub hUb hUa
      hU_indep hpre_indep_U
    refine hasSubgaussianMGF_mono (le_of_eq ?_) hms_sub
    have hmul1 : ((q : ℝ≥0) / (Q : ℝ≥0)) ^ 2 *
        (4 * (n : ℝ≥0) * N * l_B * B ^ 2 * σ_sq + N * l_KS * σ_KS_sq) =
        4 * (n : ℝ≥0) * N * l_B * B ^ 2 * ((q : ℝ≥0) / (Q : ℝ≥0)) ^ 2 * σ_sq +
          N * l_KS * ((q : ℝ≥0) / (Q : ℝ≥0)) ^ 2 * σ_KS_sq := by ring
    rw [hmul1]

/-! ### 2. Concrete Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

private noncomputable def unitUniform : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Ico (-1 / 2 : ℝ) (1 / 2))

private lemma isProbabilityMeasure_unitUniform : IsProbabilityMeasure unitUniform := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    rw [Real.volume_Ico, show (1 / 2 : ℝ) - (-1 / 2) = 1 by ring, ENNReal.ofReal_one] <;> simp

private lemma isUniform_id_unitUniform :
    MeasureTheory.pdf.IsUniform (id : ℝ → ℝ) (Set.Ico (-1 / 2 : ℝ) (1 / 2)) unitUniform :=
  MeasureTheory.pdf.IsUniform.cond

private noncomputable def radSign (u : ℝ) : ℤ := if u < 0 then -1 else 1

private lemma measurable_radSign : Measurable radSign :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

private lemma hasSubgaussianMGF_radSign :
    HasSubgaussianMGF (fun u : ℝ ↦ (radSign u : ℝ)) 1 unitUniform := by
  have _ : IsProbabilityMeasure unitUniform := isProbabilityMeasure_unitUniform
  have hI : Set.Ico (-1 / 2 : ℝ) (1 / 2) = Set.Ico (-1 / 2) 0 ∪ Set.Ico 0 (1 / 2) := by
    ext x; simp only [Set.mem_Ico, Set.mem_union]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hx : x < 0
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨not_lt.mp hx, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  have hdisj : Disjoint (Set.Ico (-1 / 2 : ℝ) 0) (Set.Ico 0 (1 / 2)) :=
    Set.Ico_disjoint_Ico_same
  have hvol : volume (Set.Ico (-1 / 2 : ℝ) (1 / 2)) = 1 := by
    rw [Real.volume_Ico, show (1 / 2 : ℝ) - (-1 / 2) = 1 by ring, ENNReal.ofReal_one]
  refine ⟨fun t ↦ Integrable.of_bound
      ((measurable_of_countable _).comp measurable_radSign |>.const_mul t |>.exp
        |>.aestronglyMeasurable)
      (Real.exp |t|) (ae_of_all _ fun u ↦ ?_), fun t ↦ ?_⟩
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hrad : |(radSign u : ℝ)| ≤ 1 := by
      dsimp [radSign]; split_ifs <;> norm_num
    calc t * (radSign u : ℝ) ≤ |t * (radSign u : ℝ)| := le_abs_self _
      _ = |t| * |(radSign u : ℝ)| := abs_mul _ _
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hrad (abs_nonneg t)
      _ = |t| := mul_one _
  · have hneg_eq : Set.EqOn (fun u ↦ Real.exp (t * (radSign u : ℝ)))
        (fun _ ↦ Real.exp (-t)) (Set.Ico (-1 / 2 : ℝ) 0) := fun u hu ↦ by
      simp [radSign, hu.2]
    have hpos_eq : Set.EqOn (fun u ↦ Real.exp (t * (radSign u : ℝ)))
        (fun _ ↦ Real.exp t) (Set.Ico (0 : ℝ) (1 / 2)) := fun u hu ↦ by
      simp [radSign, not_lt.mpr hu.1]
    have hfinI : IntegrableOn (fun u ↦ Real.exp (t * (radSign u : ℝ))) (Set.Ico (-1 / 2 : ℝ) 0) :=
      ((Real.continuous_exp.comp continuous_const).continuousOn.integrableOn_Icc.mono_set
        Set.Ico_subset_Icc_self).congr_fun (fun u hu ↦ (hneg_eq hu).symm) measurableSet_Ico
    have hfinJ : IntegrableOn (fun u ↦ Real.exp (t * (radSign u : ℝ))) (Set.Ico (0 : ℝ) (1 / 2)) :=
      ((Real.continuous_exp.comp continuous_const).continuousOn.integrableOn_Icc.mono_set
        Set.Ico_subset_Icc_self).congr_fun (fun u hu ↦ (hpos_eq hu).symm) measurableSet_Ico
    rw [mgf, unitUniform, ProbabilityTheory.cond, hvol, inv_one, one_smul,
      ← setIntegral_univ, Measure.restrict_restrict .univ, Set.univ_inter, hI,
      setIntegral_union hdisj measurableSet_Ico hfinI hfinJ,
      setIntegral_congr_fun measurableSet_Ico hneg_eq,
      setIntegral_congr_fun measurableSet_Ico hpos_eq, setIntegral_const, setIntegral_const]
    have hvol1 : volume (Set.Ico (-1 / 2 : ℝ) 0) = ENNReal.ofReal (1 / 2) := by
      rw [Real.volume_Ico, show (0 : ℝ) - (-1 / 2) = 1 / 2 by ring]
    have hvol2 : volume (Set.Ico (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by
      rw [Real.volume_Ico, show (1 / 2 : ℝ) - 0 = 1 / 2 by ring]
    simp only [Measure.real, hvol1, hvol2, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      smul_eq_mul]
    rw [show (1 / 2 : ℝ) * Real.exp (-t) + (1 / 2 : ℝ) * Real.exp t = Real.cosh t by
      rw [Real.cosh_eq]; ring]
    simpa [NNReal.coe_one, one_mul] using Real.cosh_le_exp_half_sq t

private lemma witness_radSign_subgaussian_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEMeasurable f μ) (hmap : μ.map f = unitUniform) :
    HasSubgaussianMGF (fun ω ↦ (radSign (f ω) : ℝ)) 1 μ := by
  have hbase : HasSubgaussianMGF (fun u : ℝ ↦ (radSign u : ℝ)) 1 (μ.map f) := by
    rw [hmap]; exact hasSubgaussianMGF_radSign
  exact hbase.of_map hf (Y := f) (X := fun u ↦ (radSign u : ℝ))

private lemma witness_prod01_indepFun {Ω₀ Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ₀ : Measure Ω₀) (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IndepFun (fun ω : Ω₀ × Ω₁ × Ω₂ ↦ (ω.1, ω.2.1)) (fun ω : Ω₀ × Ω₁ × Ω₂ ↦ ω.2.2)
      (μ₀.prod (μ₁.prod μ₂)) := by
  let μ : Measure (Ω₀ × Ω₁ × Ω₂) := μ₀.prod (μ₁.prod μ₂)
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (Ω₀ × Ω₁) × Ω₂ ≃ᵐ Ω₀ × Ω₁ × Ω₂) ((μ₀.prod μ₁).prod μ₂) μ :=
    measurePreserving_prodAssoc μ₀ μ₁ μ₂
  have hprod_eq : μ.map (fun ω ↦ ((ω.1, ω.2.1), ω.2.2)) = (μ₀.prod μ₁).prod μ₂ := by
    have hinv : (fun ω : Ω₀ × Ω₁ × Ω₂ ↦ ((ω.1, ω.2.1), ω.2.2)) =
        MeasurableEquiv.prodAssoc.symm := rfl
    rw [hinv, ← hassoc.symm.map_eq]
  have hfst : μ.map (fun ω : Ω₀ × Ω₁ × Ω₂ ↦ (ω.1, ω.2.1)) = μ₀.prod μ₁ := by
    have hm := Measure.map_map (measurable_fst (α := Ω₀ × Ω₁) (β := Ω₂))
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)) (μ := μ)
    exact hm.symm.trans ((congrArg (Measure.map Prod.fst) hprod_eq).trans
      measurePreserving_fst.map_eq)
  have hsnd : μ.map (fun ω : Ω₀ × Ω₁ × Ω₂ ↦ ω.2.2) = μ₂ := by
    have hm := Measure.map_map (measurable_snd (α := Ω₁) (β := Ω₂))
      (measurable_snd (α := Ω₀) (β := Ω₁ × Ω₂)) (μ := μ)
    change μ.map (Prod.snd ∘ Prod.snd) = μ₂
    rw [← hm, measurePreserving_snd.map_eq, measurePreserving_snd.map_eq]
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable).mpr ?_
  change μ.map (fun ω ↦ ((ω.1, ω.2.1), ω.2.2)) =
    (μ.map (fun ω ↦ (ω.1, ω.2.1))).prod (μ.map (fun ω ↦ ω.2.2))
  rw [hfst, hsnd, hprod_eq]

private noncomputable def witnessPreDet {n N r q Q B l_B B_KS l_KS t' : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hB_KS : 0 < B_KS) (s : Fin n → ℤ)
    (vTest : Fin r → NegacyclicModRing N t') (ct : LWECiphertext n q)
    (p : (Fin n → BootKeyRoundTable N Q l_B) × (Fin N × Fin l_KS × Fin B_KS → ℤ)) : ℝ :=
  let ctMS := bootMMPMModSwitchIn q N r ct
  let acc₀ := bootMMPMInitAcc hN Q vTest ctMS.2
  let bp := fun j ↦ rgswOfCoeff (p.1 j).1.1
  let bn := fun j ↦ rgswOfCoeff (p.1 j).1.2
  let ep := fun j ↦ rgswErrOfCoeff (p.1 j).2.1
  let en := fun j ↦ rgswErrOfCoeff (p.1 j).2.2
  let ctExt := bootMMPMSampleExtract hN hr (bootMMPMAccumulate hN B l_B bp bn ctMS.1 acc₀)
  let errAcc := bootMMPMAccumulateError hN B l_B s bp bn ep en ctMS.1 acc₀
  ((negacyclicCoeff hN (errAcc ⟨0, hr⟩) ⟨0, hN⟩ - ∑ ij : Fin N × Fin l_KS,
    p.2 (ij.1, ij.2, ⟨digitDecomp B_KS l_KS (ctExt.1 ij.1) ij.2,
      digitDecomp_lt hB_KS (ctExt.1 ij.1) ij.2⟩) : ℤ) : ℝ)

private lemma witnessPreDet_eq {n N r q Q B l_B B_KS l_KS t' : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hB_KS : 0 < B_KS) (s : Fin n → ℤ)
    (vTest : Fin r → NegacyclicModRing N t') (ct : LWECiphertext n q)
    (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N)
    (eKS : Fin N → Fin l_KS → Fin B_KS → ℤ) :
    witnessPreDet hN hr hB_KS (B := B) s vTest ct
      (fun idx ↦ bootKeyRoundData hN (bkPos idx) (bkNeg idx) (ePos idx) (eNeg idx),
        fun p ↦ eKS p.1 p.2.1 p.2.2) =
      (bootMMPMPreModSwitchError hN hr q Q B l_B B_KS l_KS hB_KS s vTest bkPos bkNeg ePos eNeg
        eKS ct : ℝ) := by
  have hbp : (fun j ↦ rgswOfCoeff
      (bootKeyRoundData hN (bkPos j) (bkNeg j) (ePos j) (eNeg j)).1.1) = bkPos :=
    funext fun j ↦ rgswOfCoeff_rgswCoeff hN (bkPos j)
  have hbn : (fun j ↦ rgswOfCoeff
      (bootKeyRoundData hN (bkPos j) (bkNeg j) (ePos j) (eNeg j)).1.2) = bkNeg :=
    funext fun j ↦ rgswOfCoeff_rgswCoeff hN (bkNeg j)
  have hep : (fun j ↦ rgswErrOfCoeff
      (bootKeyRoundData hN (bkPos j) (bkNeg j) (ePos j) (eNeg j)).2.1) = ePos :=
    funext fun j ↦ rgswErrOfCoeff_rgswErrCoeff hN (ePos j)
  have hen : (fun j ↦ rgswErrOfCoeff
      (bootKeyRoundData hN (bkPos j) (bkNeg j) (ePos j) (eNeg j)).2.2) = eNeg :=
    funext fun j ↦ rgswErrOfCoeff_rgswErrCoeff hN (eNeg j)
  dsimp only [witnessPreDet]
  simp only [hbp, hbn, hep, hen]
  rw [bootMMPMPreModSwitchError_def]

/-- Joint non-vacuity witness on genuine non-degenerate parameters (`n = 2`, `N = 4`, `r = 2`,
`t = 2`, `t' = 4`, `q = 16`, `Q = 64`, `B = 4`, `l_B = 3`, `B_KS = 4`, `l_KS = 3`, `s = ![1, -1]`,
`σ_sq = 1 > 0`, `σ_KS_sq = 1 > 0`, non-constant `f : ZMod 2 → ZMod 4`) proving all hypotheses of
Theorem 2 (`hasSubgaussianMGF_bootMMPM_error`) hold simultaneously on a concrete product space. -/
theorem bootMMPM_theorem2_intended_domain_witness :
    let hN : 0 < 4 := by decide
    let hr : 0 < 2 := by decide
    let hB_KS : 0 < 4 := by decide
    let s : Fin 2 → ℤ := ![1, -1]
    let z : NegacyclicModRing 4 64 := negacyclicGen (ZMod 64) 4
    let f : ZMod 2 → ZMod 4 := fun m ↦ if m = 0 then 1 else 3
    let f' : ZMod 16 → ZMod 4 := canonicalNegacyclicExt 16 f
    let ct : LWECiphertext 2 16 := (![2, 2], 8)
    let m : ZMod 2 := 1
    let Ω₀ := Fin 2 → (Bool × Fin 6 × Fin 4 → ℝ)
    let Ω₁ := Fin 4 × Fin 3 × Fin 4 → ℝ
    let Ω₂ := Option (Fin 2) → ℝ
    let Ω := Ω₀ × Ω₁ × Ω₂
    ∃ (μ : Measure Ω) (bkPos bkNeg : Fin 2 → Ω → RGSWCiphertext 4 64 3)
      (ePos eNeg : Fin 2 → Ω → Fin 6 → NegacyclicIntRing 4)
      (ksk : Fin 4 → Fin 3 → Fin 4 → Ω → LWECiphertext 2 64)
      (eKS : Fin 4 → Fin 3 → Fin 4 → Ω → ℤ)
      (Ub : Ω → ℝ) (Ua : Fin 2 → Ω → ℝ),
      IsProbabilityMeasure μ ∧ IsPowerOfTwo 2 ∧ IsPowerOfTwo 4 ∧ 2 < 4 ∧
        (∀ idx, s idx = 1 ∨ s idx = 0 ∨ s idx = -1) ∧ s ≠ 0 ∧ f 0 ≠ f 1 ∧
        IsNegacyclicExtension f f' ∧
        IsDecryptableLWE 2 (fun u ↦ (s u : ZMod 16)) (bootMMPMModSwitchIn 16 4 2 ct) m ∧
        (∀ ω idx, IsRGSWEncryption 4 3 z (bkPos idx ω)
          (posPartTernary (s idx) : NegacyclicModRing 4 64)
          (fun row ↦ negacyclicModHom 4 64 (ePos idx ω row))) ∧
        (∀ ω idx, IsRGSWEncryption 4 3 z (bkNeg idx ω)
          (negPartTernary (s idx) : NegacyclicModRing 4 64)
          (fun row ↦ negacyclicModHom 4 64 (eNeg idx ω row))) ∧
        (∀ ω i j v, lwePhase (fun u ↦ (s u : ZMod 64)) (ksk i j v ω) =
          (v.val : ZMod 64) * (4 : ZMod 64) ^ (j : ℕ) * negacyclicCoeff hN z i +
            (eKS i j v ω : ZMod 64)) ∧
        HasSubgaussianMGF (fun ω ↦
          ((16 : ℝ) / (64 : ℝ)) * (bootMMPMPreModSwitchError hN hr 16 64 4 3 4 3 hB_KS s
              (stdTestRingVec (ZMod 4) 4 2 f') (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω)
              (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω) (fun i j v ↦ eKS i j v ω) ct : ℝ) +
            (Ub ω - ∑ i : Fin 2, (s i : ℝ) * Ua i ω))
          (4 * 2 * 4 * 3 * 4 ^ 2 * ((16 : ℝ≥0) / (64 : ℝ≥0)) ^ 2 * 1 +
            4 * 3 * ((16 : ℝ≥0) / (64 : ℝ≥0)) ^ 2 * 1 +
            ((∑ i : Fin 2, (s i).natAbs ^ 2 : ℕ) + 1 : ℝ≥0) / 12) μ := by
  dsimp only
  have hN : 0 < 4 := by decide
  have hr : 0 < 2 := by decide
  have hB_KS : 0 < 4 := by decide
  let s : Fin 2 → ℤ := ![1, -1]
  let z : NegacyclicModRing 4 64 := negacyclicGen (ZMod 64) 4
  let f : ZMod 2 → ZMod 4 := fun m ↦ if m = 0 then 1 else 3
  let f' : ZMod 16 → ZMod 4 := canonicalNegacyclicExt 16 f
  let ct : LWECiphertext 2 16 := (![2, 2], 8)
  have : IsProbabilityMeasure unitUniform := isProbabilityMeasure_unitUniform
  let μ₀ : Measure (Fin 2 → (Bool × Fin 6 × Fin 4 → ℝ)) :=
    Measure.pi fun _ ↦ Measure.pi fun _ ↦ unitUniform
  let μ₁ : Measure (Fin 4 × Fin 3 × Fin 4 → ℝ) := Measure.pi fun _ ↦ unitUniform
  let μ₂ : Measure (Option (Fin 2) → ℝ) := Measure.pi fun _ ↦ unitUniform
  let Ω₀ := Fin 2 → (Bool × Fin 6 × Fin 4 → ℝ)
  let Ω₁ := Fin 4 × Fin 3 × Fin 4 → ℝ
  let Ω₂ := Option (Fin 2) → ℝ
  let Ω := Ω₀ × Ω₁ × Ω₂
  let μ : Measure Ω := μ₀.prod (μ₁.prod μ₂)
  let ePos : Fin 2 → Ω → Fin 6 → NegacyclicIntRing 4 := fun idx ω row ↦
    ∑ m : Fin 4, radSign (ω.1 idx (true, row, m)) • (negacyclicGen ℤ 4) ^ (m : ℕ)
  let eNeg : Fin 2 → Ω → Fin 6 → NegacyclicIntRing 4 := fun idx ω row ↦
    ∑ m : Fin 4, radSign (ω.1 idx (false, row, m)) • (negacyclicGen ℤ 4) ^ (m : ℕ)
  let bkPos : Fin 2 → Ω → RGSWCiphertext 4 64 3 := fun idx ω ↦
    (posPartTernary (s idx) : NegacyclicModRing 4 64) • gadgetMatrix 4 64 4 3 +
      Matrix.of fun row col ↦ if col = 1 then negacyclicModHom 4 64 (ePos idx ω row) else 0
  let bkNeg : Fin 2 → Ω → RGSWCiphertext 4 64 3 := fun idx ω ↦
    (negPartTernary (s idx) : NegacyclicModRing 4 64) • gadgetMatrix 4 64 4 3 +
      Matrix.of fun row col ↦ if col = 1 then negacyclicModHom 4 64 (eNeg idx ω row) else 0
  let eKS : Fin 4 → Fin 3 → Fin 4 → Ω → ℤ := fun i j v ω ↦ radSign (ω.2.1 (i, j, v))
  let ksk : Fin 4 → Fin 3 → Fin 4 → Ω → LWECiphertext 2 64 := fun i j v ω ↦
    (0, (v.val : ZMod 64) * (4 : ZMod 64) ^ (j : ℕ) * negacyclicCoeff hN z i +
      (eKS i j v ω : ZMod 64))
  let Ub : Ω → ℝ := fun ω ↦ ω.2.2 none
  let Ua : Fin 2 → Ω → ℝ := fun i ω ↦ ω.2.2 (some i)
  have hf_neg : IsNegacyclic f := isNegacyclic_iff.mpr fun k ↦ by fin_cases k; decide
  have hf_ext : IsNegacyclicExtension f f' :=
    isNegacyclicExtension_canonicalNegacyclicExt (by decide) ⟨1, rfl⟩ (by decide) ⟨8, rfl⟩ hf_neg
  have hs : ∀ idx : Fin 2, s idx = 1 ∨ s idx = 0 ∨ s idx = -1 := fun idx ↦ by
    fin_cases idx <;> simp [s]
  have hct_ms : bootMMPMModSwitchIn 16 4 2 ct = ct := by
    rw [bootMMPMModSwitchIn_def, modulusSwitch_def]
    ext i
    · fin_cases i
      · change (roundNearestRat (((2 : ZMod 16).val * 16 : ℕ) / (16 : ℚ)) : ZMod 16) = 2
        rw [show ((2 : ZMod 16)).val = 2 by decide]; norm_num [roundNearestRat_def]
      · change (roundNearestRat (((2 : ZMod 16).val * 16 : ℕ) / (16 : ℚ)) : ZMod 16) = 2
        rw [show ((2 : ZMod 16)).val = 2 by decide]; norm_num [roundNearestRat_def]
    · simp only [ct, roundNearestRat_def]
      rw [show ((8 : ZMod 16)).val = 8 by decide]; norm_num
  have hdec : IsDecryptableLWE 2 (fun u ↦ (s u : ZMod 16)) (bootMMPMModSwitchIn 16 4 2 ct) 1 := by
    rw [hct_ms, isDecryptableLWE_iff]; refine ⟨0, ?_, by decide⟩
    rw [isLWEEncryption_iff, lwePhase_apply, dotProduct, Fin.sum_univ_two]; decide
  have hbkPos_enc : ∀ ω idx, IsRGSWEncryption 4 3 z (bkPos idx ω)
      (posPartTernary (s idx) : NegacyclicModRing 4 64)
      (fun row ↦ negacyclicModHom 4 64 (ePos idx ω row)) := fun ω idx ↦ by
    rw [isRGSWEncryption_def]; intro row
    simp only [bkPos, rgswPhase_def, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      show ((0 : Fin 2) = 1) = False by decide, ↓reduceIte, smul_eq_mul, mul_sub]
    norm_num; ring
  have hbkNeg_enc : ∀ ω idx, IsRGSWEncryption 4 3 z (bkNeg idx ω)
      (negPartTernary (s idx) : NegacyclicModRing 4 64)
      (fun row ↦ negacyclicModHom 4 64 (eNeg idx ω row)) := fun ω idx ↦ by
    rw [isRGSWEncryption_def]; intro row
    simp only [bkNeg, rgswPhase_def, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      show ((0 : Fin 2) = 1) = False by decide, ↓reduceIte, smul_eq_mul, mul_sub]
    norm_num; ring
  have hksk_eq : ∀ ω i j v, lwePhase (fun u ↦ (s u : ZMod 64)) (ksk i j v ω) =
      (v.val : ZMod 64) * (4 : ZMod 64) ^ (j : ℕ) * negacyclicCoeff hN z i +
        (eKS i j v ω : ZMod 64) := fun ω i j v ↦ by
    simp [ksk, lwePhase_apply, dotProduct]
  let rdOf : Fin 2 → (Bool × Fin 6 × Fin 4 → ℤ) → BootKeyRoundTable 4 64 3 := fun idx g ↦
    let ep : Fin 6 → NegacyclicIntRing 4 := fun r ↦
      ∑ m : Fin 4, g (true, r, m) • (negacyclicGen ℤ 4) ^ (m : ℕ)
    let en : Fin 6 → NegacyclicIntRing 4 := fun r ↦
      ∑ m : Fin 4, g (false, r, m) • (negacyclicGen ℤ 4) ^ (m : ℕ)
    let bp : RGSWCiphertext 4 64 3 := (posPartTernary (s idx) : NegacyclicModRing 4 64) •
      gadgetMatrix 4 64 4 3 + Matrix.of fun r c ↦
        if c = 1 then negacyclicModHom 4 64 (ep r) else 0
    let bn : RGSWCiphertext 4 64 3 := (negPartTernary (s idx) : NegacyclicModRing 4 64) •
      gadgetMatrix 4 64 4 3 + Matrix.of fun r c ↦
        if c = 1 then negacyclicModHom 4 64 (en r) else 0
    bootKeyRoundData hN bp bn ep en
  have : Countable (ZMod 64) := inferInstance
  have : Countable (BootKeyRoundTable 4 64 3) := inferInstance
  have : MeasurableSingletonClass (BootKeyRoundTable 4 64 3) := inferInstance
  have hcount_rd : Countable (BootKeyRoundTable 4 64 3) := inferInstance
  have hdisc_rd : DiscreteMeasurableSpace (BootKeyRoundTable 4 64 3) :=
    @MeasurableSingletonClass.toDiscreteMeasurableSpace _ _ _ hcount_rd
  have hcount_fn : Countable (Bool × Fin 6 × Fin 4 → ℤ) := inferInstance
  have hdisc_fn : DiscreteMeasurableSpace (Bool × Fin 6 × Fin 4 → ℤ) :=
    @MeasurableSingletonClass.toDiscreteMeasurableSpace _ _ _ hcount_fn
  let toSign0 : Ω₀ → Fin 2 → (Bool × Fin 6 × Fin 4 → ℤ) := fun x idx p ↦ radSign (x idx p)
  have hm_toSign0 : ∀ idx, Measurable fun x : Ω₀ ↦ toSign0 x idx := fun idx ↦
    Measurable.of_eval fun p ↦ measurable_radSign.comp
      ((measurable_pi_apply p).comp (measurable_pi_apply idx))
  have hbk_meas : ∀ idx : Fin 2, AEMeasurable
      (fun ω ↦ bootKeyRoundData hN (bkPos idx ω) (bkNeg idx ω) (ePos idx ω) (eNeg idx ω)) μ :=
    fun idx ↦ ((Measurable.of_discrete (f := rdOf idx)).comp
      ((hm_toSign0 idx).comp measurable_fst)).aemeasurable
  have hpi₀_full : iIndepFun (fun (idx : Fin 2) (x : Ω₀) ↦ toSign0 x idx) μ₀ :=
    iIndepFun_pi (X := fun (_ : Fin 2) (y : Bool × Fin 6 × Fin 4 → ℝ) (p : Bool × Fin 6 × Fin 4) ↦
      radSign (y p)) fun _ ↦
      (Measurable.of_eval fun p ↦ measurable_radSign.comp (measurable_pi_apply p)).aemeasurable
  have hbk_round_indep : iIndepFun (fun (idx : Fin 2) ω ↦
      bootKeyRoundData hN (bkPos idx ω) (bkNeg idx ω) (ePos idx ω) (eNeg idx ω)) μ := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun idx ↦ (hm_toSign0 idx).aemeasurable).mp
      hpi₀_full
    have h2 : iIndepFun (fun idx (ω : Ω) ↦ toSign0 ω.1 idx) μ := by
      refine (iIndepFun_iff_map_fun_eq_pi_map fun idx ↦
        ((hm_toSign0 idx).comp measurable_fst).aemeasurable).mpr ?_
      change μ.map ((fun x idx ↦ toSign0 x idx) ∘ Prod.fst) = _
      rw [← AEMeasurable.map_map_of_aemeasurable
          (Measurable.of_eval fun idx ↦ hm_toSign0 idx).aemeasurable
          measurable_fst.aemeasurable, measurePreserving_fst.map_eq, h1]
      congr 1; funext idx
      rw [← (measurePreserving_fst (μ := μ₀) (ν := μ₁.prod μ₂)).map_eq,
        AEMeasurable.map_map_of_aemeasurable (hm_toSign0 idx).aemeasurable
          measurable_fst.aemeasurable]
    exact h2.comp (fun idx ↦ rdOf idx) fun idx ↦ Measurable.of_discrete
  have hmap_fst_idx : ∀ idx : Fin 2,
      μ.map (fun ω : Ω ↦ ω.1 idx) = Measure.pi fun _ : Bool × Fin 6 × Fin 4 ↦ unitUniform :=
    fun idx ↦ by
      change μ.map ((fun x : Ω₀ ↦ x idx) ∘ Prod.fst) = _
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply idx).aemeasurable
          measurable_fst.aemeasurable, measurePreserving_fst.map_eq,
        (measurePreserving_eval _ idx).map_eq]
  have he_round_indep : ∀ idx : Fin 2, iIndepFun (fun (p : Bool × Fin 6 × Fin 4) ω ↦
      ((negacyclicCoeff hN ((if p.1 then ePos idx ω else eNeg idx ω) p.2.1) p.2.2 : ℤ) : ℝ)) μ := by
    intro idx
    have hpi_inner : iIndepFun (fun (p : Bool × Fin 6 × Fin 4) (y : Bool × Fin 6 × Fin 4 → ℝ) ↦
        (radSign (y p) : ℝ)) (Measure.pi fun _ ↦ unitUniform) :=
      iIndepFun_pi (X := fun _ u ↦ (radSign u : ℝ)) fun _ ↦
        ((measurable_of_countable _).comp measurable_radSign).aemeasurable
    have h_eq : ∀ (p : Bool × Fin 6 × Fin 4) (ω : Ω),
        ((negacyclicCoeff hN ((if p.1 then ePos idx ω else eNeg idx ω) p.2.1) p.2.2 : ℤ) : ℝ) =
          (radSign (ω.1 idx p) : ℝ) := fun p ω ↦ by
      rcases p with ⟨b, r, m⟩
      cases b
      · change ((negacyclicCoeff hN (eNeg idx ω r) m : ℤ) : ℝ) = _
        simp only [eNeg, negacyclicCoeff_sum, negacyclicCoeff_smul, negacyclicCoeff_gen_pow]
        simp
      · change ((negacyclicCoeff hN (ePos idx ω r) m : ℤ) : ℝ) = _
        simp only [ePos, negacyclicCoeff_sum, negacyclicCoeff_smul, negacyclicCoeff_gen_pow]
        simp
    simp_rw [h_eq]
    have hmeas_p : ∀ p, Measurable fun y : Bool × Fin 6 × Fin 4 → ℝ ↦ (radSign (y p) : ℝ) :=
      fun p ↦ (measurable_of_countable _).comp (measurable_radSign.comp (measurable_pi_apply p))
    refine (iIndepFun_iff_map_fun_eq_pi_map fun p ↦
      ((hmeas_p p).comp ((measurable_pi_apply idx).comp measurable_fst)).aemeasurable).mpr ?_
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun p ↦ (hmeas_p p).aemeasurable).mp hpi_inner
    change μ.map ((fun y p ↦ (radSign (y p) : ℝ)) ∘ fun ω ↦ ω.1 idx) = _
    rw [← AEMeasurable.map_map_of_aemeasurable
        (Measurable.of_eval hmeas_p).aemeasurable
        ((measurable_pi_apply idx).comp measurable_fst).aemeasurable, hmap_fst_idx idx, h1]
    congr 1; funext p
    rw [← hmap_fst_idx idx, AEMeasurable.map_map_of_aemeasurable (hmeas_p p).aemeasurable
      ((measurable_pi_apply idx).comp measurable_fst).aemeasurable]
  have he_round_sub : ∀ (idx : Fin 2) (p : Bool × Fin 6 × Fin 4), HasSubgaussianMGF
      (fun ω ↦ ((negacyclicCoeff hN
        ((if p.1 then ePos idx ω else eNeg idx ω) p.2.1) p.2.2 : ℤ) : ℝ)) 1 μ := by
    intro idx p
    have h_eq : (fun ω : Ω ↦ ((negacyclicCoeff hN
        ((if p.1 then ePos idx ω else eNeg idx ω) p.2.1) p.2.2 : ℤ) : ℝ)) =
        (fun u ↦ (radSign u : ℝ)) ∘ (fun ω : Ω ↦ ω.1 idx p) := by
      funext ω; rcases p with ⟨b, r, m⟩
      cases b
      · change ((negacyclicCoeff hN (eNeg idx ω r) m : ℤ) : ℝ) = _
        simp only [eNeg, negacyclicCoeff_sum, negacyclicCoeff_smul, negacyclicCoeff_gen_pow]
        simp
      · change ((negacyclicCoeff hN (ePos idx ω r) m : ℤ) : ℝ) = _
        simp only [ePos, negacyclicCoeff_sum, negacyclicCoeff_smul, negacyclicCoeff_gen_pow]
        simp
    rw [h_eq]
    have hcoord_mp : Measure.map (fun ω : Ω ↦ ω.1 idx p) μ = unitUniform := by
      change μ.map ((fun y : Bool × Fin 6 × Fin 4 → ℝ ↦ y p) ∘ fun ω : Ω ↦ ω.1 idx) = _
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply p).aemeasurable
          ((measurable_pi_apply idx).comp measurable_fst).aemeasurable,
        hmap_fst_idx idx, (measurePreserving_eval _ p).map_eq]
    exact witness_radSign_subgaussian_map
      ((measurable_pi_apply p).comp ((measurable_pi_apply idx).comp measurable_fst)).aemeasurable
      hcoord_mp
  have hmap₁ : μ.map (fun ω : Ω ↦ ω.2.1) = μ₁ := by
    have hm := Measure.map_map (measurable_fst (α := Ω₁) (β := Ω₂))
      (measurable_snd (α := Ω₀) (β := Ω₁ × Ω₂)) (μ := μ)
    change μ.map (Prod.fst ∘ Prod.snd) = μ₁
    rw [← hm, measurePreserving_snd.map_eq, measurePreserving_fst.map_eq]
  have heKS_indep : iIndepFun (fun (p : Fin 4 × Fin 3 × Fin 4) ω ↦ eKS p.1 p.2.1 p.2.2 ω) μ := by
    have hpi₁ : iIndepFun (fun (p : Fin 4 × Fin 3 × Fin 4) (y : Ω₁) ↦ radSign (y p)) μ₁ :=
      iIndepFun_pi (X := fun _ u ↦ radSign u) fun _ ↦ measurable_radSign.aemeasurable
    have hmeas₁ : ∀ p : Fin 4 × Fin 3 × Fin 4, Measurable fun y : Ω₁ ↦ radSign (y p) :=
      fun p ↦ measurable_radSign.comp (measurable_pi_apply p)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun p ↦
      ((hmeas₁ p).comp (measurable_fst.comp measurable_snd)).aemeasurable).mpr ?_
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun p ↦ (hmeas₁ p).aemeasurable).mp hpi₁
    have hmap_lhs : μ.map (fun ω (p : Fin 4 × Fin 3 × Fin 4) ↦ eKS p.1 p.2.1 p.2.2 ω) =
        μ₁.map (fun y (p : Fin 4 × Fin 3 × Fin 4) ↦ radSign (y p)) := by
      have hm := Measure.map_map (Measurable.of_eval hmeas₁)
        (measurable_fst.comp measurable_snd) (μ := μ)
      exact hm.symm.trans (congrArg (Measure.map _) hmap₁)
    have hmap_rhs : ∀ p : Fin 4 × Fin 3 × Fin 4, μ.map (fun ω : Ω ↦ eKS p.1 p.2.1 p.2.2 ω) =
        μ₁.map (fun y : Ω₁ ↦ radSign (y p)) := fun p ↦ by
      have hm := Measure.map_map (hmeas₁ p) (measurable_fst.comp measurable_snd) (μ := μ)
      exact hm.symm.trans (congrArg (Measure.map _) hmap₁)
    change μ.map (fun ω (p : Fin 4 × Fin 3 × Fin 4) ↦ eKS p.1 p.2.1 p.2.2 ω) =
      Measure.pi fun p : Fin 4 × Fin 3 × Fin 4 ↦ μ.map (fun ω : Ω ↦ eKS p.1 p.2.1 p.2.2 ω)
    rw [hmap_lhs, h1]
    congr 1; funext p
    exact (hmap_rhs p).symm
  have heKS_sub : ∀ p : Fin 4 × Fin 3 × Fin 4,
      HasSubgaussianMGF (fun ω ↦ (eKS p.1 p.2.1 p.2.2 ω : ℝ)) 1 μ := fun p ↦ by
    have hmap_p : μ.map (fun ω : Ω ↦ ω.2.1 p) = unitUniform := by
      have hm := Measure.map_map (measurable_pi_apply (X := fun _ ↦ ℝ) p)
        (measurable_fst.comp measurable_snd) (μ := μ)
      exact hm.symm.trans ((congrArg (Measure.map _) hmap₁).trans
        (measurePreserving_eval _ p).map_eq)
    exact witness_radSign_subgaussian_map
      ((measurable_pi_apply p).comp (measurable_fst.comp measurable_snd)).aemeasurable hmap_p
  have hKS_indep_bk : IndepFun
      (fun ω (idx : Fin 2) ↦
        bootKeyRoundData hN (bkPos idx ω) (bkNeg idx ω) (ePos idx ω) (eNeg idx ω))
      (fun ω (p : Fin 4 × Fin 3 × Fin 4) ↦ eKS p.1 p.2.1 p.2.2 ω) μ := by
    have hfst_snd := indepFun_prod (μ := μ₀) (ν := μ₁.prod μ₂)
      (Measurable.of_eval hm_toSign0)
      (Measurable.of_eval fun p : Fin 4 × Fin 3 × Fin 4 ↦
        (measurable_radSign.comp (measurable_pi_apply p)).comp measurable_fst)
    exact hfst_snd.comp (Measurable.of_eval fun idx ↦ (Measurable.of_discrete (f := rdOf idx)).comp
      (measurable_pi_apply idx)) measurable_id
  have hmap2 : μ.map (fun ω : Ω ↦ ω.2.2) = μ₂ := by
    have hm := Measure.map_map (measurable_snd (α := Ω₁) (β := Ω₂))
      (measurable_snd (α := Ω₀) (β := Ω₁ × Ω₂)) (μ := μ)
    change μ.map (Prod.snd ∘ Prod.snd) = μ₂
    rw [← hm, measurePreserving_snd.map_eq, measurePreserving_snd.map_eq]
  have hUb : MeasureTheory.pdf.IsUniform Ub (Set.Ico (-1 / 2 : ℝ) (1 / 2)) μ := by
    refine ⟨((measurable_pi_apply none).comp (measurable_snd.comp measurable_snd)).aemeasurable, ?_⟩
    have hm := Measure.map_map (measurable_pi_apply (X := fun _ ↦ ℝ) none)
      (measurable_snd.comp measurable_snd) (μ := μ)
    have hm' : μ.map Ub = unitUniform :=
      hm.symm.trans ((congrArg (Measure.map _) hmap2).trans (measurePreserving_eval _ none).map_eq)
    rw [hm', ← Measure.map_id (μ := unitUniform)]; exact isUniform_id_unitUniform.map_eq
  have hUa : ∀ i : Fin 2, MeasureTheory.pdf.IsUniform (Ua i) (Set.Ico (-1 / 2 : ℝ) (1 / 2)) μ :=
    fun i ↦ by
      refine ⟨((measurable_pi_apply (some i)).comp
        (measurable_snd.comp measurable_snd)).aemeasurable, ?_⟩
      have hm := Measure.map_map (measurable_pi_apply (X := fun _ ↦ ℝ) (some i))
        (measurable_snd.comp measurable_snd) (μ := μ)
      have hm' : μ.map (Ua i) = unitUniform :=
        hm.symm.trans ((congrArg (Measure.map _) hmap2).trans
          (measurePreserving_eval _ (some i)).map_eq)
      rw [hm', ← Measure.map_id (μ := unitUniform)]; exact isUniform_id_unitUniform.map_eq
  have hU_indep : iIndepFun (fun o : Option (Fin 2) ↦ Option.elim o Ub Ua) μ := by
    have hpi₂ : iIndepFun (fun (o : Option (Fin 2)) (y : Ω₂) ↦ y o) μ₂ :=
      iIndepFun_pi (X := fun _ u ↦ u) fun _ ↦ measurable_id.aemeasurable
    have h_eq : ∀ o : Option (Fin 2), Option.elim o Ub Ua =
        (fun y : Ω₂ ↦ y o) ∘ (fun ω : Ω ↦ ω.2.2) := by
      rintro (_ | i) <;> rfl
    simp_rw [h_eq]
    refine (iIndepFun_iff_map_fun_eq_pi_map fun o ↦
      ((measurable_pi_apply o).comp (measurable_snd.comp measurable_snd)).aemeasurable).mpr ?_
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun o ↦
      (measurable_pi_apply o).aemeasurable).mp hpi₂
    have hmap_lhs : μ.map (fun ω (o : Option (Fin 2)) ↦ ω.2.2 o) =
        μ₂.map (fun (y : Ω₂) (o : Option (Fin 2)) ↦ y o) := by
      have hm := Measure.map_map (measurable_id (α := Ω₂))
        (measurable_snd.comp measurable_snd) (μ := μ)
      exact hm.symm.trans (congrArg (Measure.map _) hmap2)
    have hmap_o : ∀ o : Option (Fin 2),
        μ₂.map (fun y : Ω₂ ↦ y o) = μ.map ((fun y : Ω₂ ↦ y o) ∘ (fun ω : Ω ↦ ω.2.2)) :=
      fun o ↦ by
        have hm_o := Measure.map_map (measurable_pi_apply (X := fun _ ↦ ℝ) o)
          (measurable_snd.comp measurable_snd) (μ := μ)
        exact (hm_o.symm.trans (congrArg (Measure.map _) hmap2)).symm
    change μ.map (fun ω (o : Option (Fin 2)) ↦ ω.2.2 o) =
      Measure.pi fun o : Option (Fin 2) ↦ μ.map ((fun y : Ω₂ ↦ y o) ∘ (fun ω : Ω ↦ ω.2.2))
    rw [hmap_lhs, h1]
    congr 1; funext o
    exact hmap_o o
  have hpre_indep_U : IndepFun
      (fun ω ↦ (bootMMPMPreModSwitchError hN hr 16 64 4 3 4 3 hB_KS s
          (stdTestRingVec (ZMod 4) 4 2 f') (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω)
          (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω) (fun i j v ↦ eKS i j v ω) ct : ℝ))
      (fun ω (o : Option (Fin 2)) ↦ Option.elim o (Ub ω) (fun i ↦ Ua i ω)) μ := by
    let leftFn : Ω₀ × Ω₁ → (Fin 2 → BootKeyRoundTable 4 64 3) × (Fin 4 × Fin 3 × Fin 4 → ℤ) :=
      fun x ↦ (fun idx ↦ rdOf idx (toSign0 x.1 idx), fun p ↦ radSign (x.2 p))
    have hmeas_left : Measurable leftFn :=
      (Measurable.of_eval fun idx ↦ (Measurable.of_discrete (f := rdOf idx)).comp
        ((hm_toSign0 idx).comp measurable_fst)).prodMk (Measurable.of_eval fun p ↦
          measurable_radSign.comp ((measurable_pi_apply p).comp measurable_snd))
    have h01_ind : IndepFun (fun ω : Ω ↦ (ω.1, ω.2.1)) (fun ω : Ω ↦ ω.2.2) μ :=
      witness_prod01_indepFun μ₀ μ₁ μ₂
    have hcount_pair : Countable
        ((Fin 2 → BootKeyRoundTable 4 64 3) × (Fin 4 × Fin 3 × Fin 4 → ℤ)) := inferInstance
    have hdisc_pair : DiscreteMeasurableSpace
        ((Fin 2 → BootKeyRoundTable 4 64 3) × (Fin 4 × Fin 3 × Fin 4 → ℤ)) :=
      @MeasurableSingletonClass.toDiscreteMeasurableSpace _ _ _ hcount_pair
    have hcomp := h01_ind.comp
      ((Measurable.of_discrete (f := witnessPreDet hN hr hB_KS (B := 4) s
        (stdTestRingVec (ZMod 4) 4 2 f') ct)).comp hmeas_left)
      (Measurable.of_eval fun o : Option (Fin 2) ↦ measurable_pi_apply o)
    refine hcomp.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · exact witnessPreDet_eq hN hr hB_KS s (stdTestRingVec (ZMod 4) 4 2 f') ct
        (fun j ↦ bkPos j ω) (fun j ↦ bkNeg j ω) (fun j ↦ ePos j ω) (fun j ↦ eNeg j ω)
        (fun i j v ↦ eKS i j v ω)
    · funext o; rcases o with _ | i <;> rfl
  have hthm2 := hasSubgaussianMGF_bootMMPM_error hN hr (by decide : 0 < 16) (by decide : 0 < 64)
    (by decide : 0 < 4) hB_KS (by decide : 64 ≤ 4 ^ 3) (by decide : 64 ≤ 4 ^ 3)
    (by decide : 0 < 4) (by decide : 4 ∣ 16) (by decide : 4 ∣ 64) hf_ext z s hs
    hbkPos_enc hbkNeg_enc hksk_eq hbk_meas hbk_round_indep he_round_indep he_round_sub
    heKS_indep heKS_sub hKS_indep_bk hUb hUa hU_indep ct hpre_indep_U 1 hdec
  refine ⟨μ, bkPos, bkNeg, ePos, eNeg, ksk, eKS, Ub, Ua, inferInstance, isPowerOfTwo_two,
    isPowerOfTwo_pow_two 2, by decide, hs, fun h0 ↦ by simpa [s] using congrFun h0 0, by decide,
    hf_ext, hdec, hbkPos_enc, hbkNeg_enc, hksk_eq, hthm2.2.2⟩

end Papers.arxiv_2310_12441
