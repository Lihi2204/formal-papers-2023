module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Liu, Mengting Wang, Zixian Li,
   "Quantum All-Subkeys-Recovery Attacks on 6-round Feistel-2* Structure Based on
   Multi-Equations Quantum Claw Finding", arXiv:2309.13548, https://arxiv.org/abs/2309.13548,
   DOI: https://doi.org/10.1007/s11128-023-03877-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_13548.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 6-Round Feistel-2* All-Subkeys-Recovery Attack and Complexity Analysis (Sections 4.2 & 5)

Formalization of the 6-round Feistel-2* differential cryptanalysis, Grover subkey recovery,
and asymptotic complexity comparison in Sections 4.2 and 5 (Tables 2 and 3) of arXiv:2309.13548.

## Main definitions

* `Papers.«arxiv-2309.13548».k5MatchFn`: repaired decryption-side matching function for `K₅`
  recovery (Section 4.2, eq. (18)).
* `Papers.«arxiv-2309.13548».cosetEquivKeys`: explicit one-parameter family `Φ_δ(K)` of distinct
  6-round Feistel-2* key schedules that agree identically on the coset `F₁(L₁) ⊕ R₁ = C`.

## Main results

* `Papers.«arxiv-2309.13548».feistel2Star6_subkeys_form_multi_claw`: for any three plaintexts
  satisfying `F₁(L₁^(i)) ⊕ R₁^(i) = C`, `(K₂', K₆)` is a multi-equation claw of `(f₁, f₂)` and
  `(g₁, g₂)` (eqs. (10)–(17)).
* `Papers.«arxiv-2309.13548».feistel2Star6_eq8_literal_counterexample` and
  `feistel2Star6_eq18_literal_counterexample`: counterexamples to the swapped `(L₇, R₇)` and
  missing `⊕ K₅` in printed eqs. (8) and (18), paired with exact repaired identities
  `feistel2Star6_dec_L4` and `feistel2Star6_k5_match`.
* `Papers.«arxiv-2309.13548».feistel2Star6_coset_key_equiv`,
  `feistel2Star6_single_coset_nonidentifiable`, and `feistel2Star6_deltaL1_tautology`:
  information-theoretic disproof showing that plaintexts restricted to a single coset
  `F₁(L₁) ⊕ R₁ = C` leave `(K₁, K₂, K₃)` unidentifiable and make Table 2's `ΔL₁` test tautological.
* `Papers.«arxiv-2309.13548».feistel2Star6_fourth_pair_k1_eq`,
  `feistel2Star6_recover_k2_k3`, and `feistel2Star6_grover_subkey_recovery`:
  repaired 4-pair (`O(1)` data) all-subkeys recovery using `Cslib.Quantum.grover_success` in
  `≤ (π / 4) * 2^(n / 4)` queries per Grover stage.
* `Papers.«arxiv-2309.13548».feistelAttackQubits_isTheta`,
  `feistelAttackQubits_not_isBigO_linear`, `total_query_isBigO`, `beats_yang_classical`,
  `beats_ito_data_and_qubits`: exact Section 5 / Table 3 asymptotic complexity bounds and
  refutation of the `O(n)` qubit remark in lines 83 and 502.
-/

public section

namespace Papers.arxiv_2309_13548

open Asymptotics Filter
open Cslib.BitString
open Cslib.Quantum

/-! ### Section 4.2: Algebraic identities for 6-round Feistel-2* -/

section AlgebraicAttack

variable {G : Type*} [AddCommGroup G]

private theorem add_self_cancel (hchar : ∀ x : G, x + x = 0) (a b : G) :
    a + b + a = b := by
  rw [add_comm a b, add_assoc, hchar, add_zero]

private theorem sub_eq_add_of_add_self (hchar : ∀ x : G, x + x = 0) (a b : G) :
    a - b = a + b := by
  have hneg : -b = b := eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; simp [hchar])
  rw [sub_eq_add_neg, hneg]

/-- Round 1 state under the plaintext selection rule `F₁(L₁) + R₁ = C` (eq. (4)):
`L₂ = C + K₁`, `R₂ = L₁`. -/
theorem feistel2Star6_round1_of_rule (F : Fin 6 → G → G) (K : Fin 6 → G)
    {L₁ R₁ C : G} (hrule : F 0 L₁ + R₁ = C) :
    feistel2StarState F K (L₁, R₁) 1 = (C + K 0, L₁) := by
  have h1 := feistel2StarState_succ F K (L₁, R₁) 0
  rw [show (0 : Fin 6).castSucc = (0 : Fin 7) from rfl,
    feistel2StarState_zero, feistel2StarRoundEquiv_apply] at h1
  rw [show (1 : Fin 7) = (0 : Fin 6).succ from rfl, h1]
  ext
  · dsimp only
    rw [add_comm R₁ (F 0 L₁), hrule]
  · rfl

/-- Round 2 state under `F₁(L₁) + R₁ = C` and equivalent subkeys `K₁', K₂'` (eqs. (5)–(6)):
`L₃ = L₁ + K₂'`, `R₃ = C + K₁`. -/
theorem feistel2Star6_round2_of_rule (F : Fin 6 → G → G) (K : Fin 6 → G)
    {L₁ R₁ C : G} (hrule : F 0 L₁ + R₁ = C) :
    feistel2StarState F K (L₁, R₁) 2 = (L₁ + equivSubkey2 F K C, C + K 0) := by
  have h2 := feistel2StarState_succ F K (L₁, R₁) 1
  rw [show (1 : Fin 6).castSucc = (1 : Fin 7) from rfl,
    feistel2Star6_round1_of_rule F K hrule, feistel2StarRoundEquiv_apply] at h2
  rw [show (2 : Fin 7) = (1 : Fin 6).succ from rfl, h2]
  ext
  · simp only [equivSubkey2_eq, equivSubkey1_eq, add_comm C (K 0), add_assoc]
  · rfl

/-- Round 3 state (`L₄` and `R₄`) in the encryption direction (eq. (7), line 384):
`L₄ = F₃(L₁ + K₂') + C + K₁ + K₃` and `R₄ = L₁ + K₂'`. -/
theorem feistel2Star6_round3_of_rule (F : Fin 6 → G → G) (K : Fin 6 → G)
    {L₁ R₁ C : G} (hrule : F 0 L₁ + R₁ = C) :
    feistel2StarState F K (L₁, R₁) 3 =
      (F 2 (L₁ + equivSubkey2 F K C) + C + K 0 + K 2, L₁ + equivSubkey2 F K C) := by
  have h3 := feistel2StarState_succ F K (L₁, R₁) 2
  rw [show (2 : Fin 6).castSucc = (2 : Fin 7) from rfl,
    feistel2Star6_round2_of_rule F K hrule, feistel2StarRoundEquiv_apply] at h3
  rw [show (3 : Fin 7) = (2 : Fin 6).succ from rfl, h3]
  ext
  · dsimp only
    abel
  · rfl

/-- Differential matching value `ΔL₄` in the encryption direction (eq. (9), line 392):
`L₄ + L₄' = F₃(L₁ + K₂') + F₃(L₁' + K₂') = attackF F₃ L₁ L₁' K₂'`. -/
theorem feistel2Star6_deltaL4_enc (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) {L₁ R₁ L₁' R₁' C : G}
    (h1 : F 0 L₁ + R₁ = C) (h2 : F 0 L₁' + R₁' = C) :
    (feistel2StarState F K (L₁, R₁) 3).1 + (feistel2StarState F K (L₁', R₁') 3).1 =
      attackF (F 2) L₁ L₁' (equivSubkey2 F K C) := by
  rw [feistel2Star6_round3_of_rule F K h1, feistel2Star6_round3_of_rule F K h2, attackF_eq]
  have hc : (C + K 0 + K 2) + (C + K 0 + K 2) = 0 := hchar _
  calc
    (F 2 (L₁ + equivSubkey2 F K C) + C + K 0 + K 2) +
        (F 2 (L₁' + equivSubkey2 F K C) + C + K 0 + K 2)
      = F 2 (L₁ + equivSubkey2 F K C) + F 2 (L₁' + equivSubkey2 F K C) +
          ((C + K 0 + K 2) + (C + K 0 + K 2)) := by abel
    _ = F 2 (L₁ + equivSubkey2 F K C) + F 2 (L₁' + equivSubkey2 F K C) := by
        rw [hc, add_zero]

/-! #### Exact backward decryption equations from `(L₇, R₇)` -/

private theorem state_prev_eq (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) (p : G × G) (r : Fin 6) :
    feistel2StarState F K p r.castSucc =
      ((feistel2StarState F K p r.succ).2,
        (feistel2StarState F K p r.succ).1 + F r (feistel2StarState F K p r.succ).2 + K r) := by
  have hs := feistel2StarState_succ F K p r
  have hinv := congrArg (feistel2StarRoundEquiv (F r) (K r)).symm hs
  rw [Equiv.symm_apply_apply] at hinv
  rw [← hinv]
  rcases h : feistel2StarState F K p r.succ with ⟨L', R'⟩
  exact feistel2StarRoundEquiv_symm_apply_of_add_self hchar (F r) (K r) L' R'

/-- Decryption of round 6: `(L₆, R₆) = (R₇, L₇ + F₆(R₇) + K₆)`. -/
theorem feistel2Star6_dec_round5 (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) (p : G × G) :
    let ct := feistel2Star6 F K p
    feistel2StarState F K p 5 = (ct.2, ct.1 + F 5 ct.2 + K 5) := by
  have h := state_prev_eq hchar F K p 5
  simpa [show (5 : Fin 6).castSucc = (5 : Fin 7) from rfl,
    show (5 : Fin 6).succ = (6 : Fin 7) from rfl, feistel2StarState_last] using h

/-- Decryption of rounds 6 and 5:
`L₅ = L₇ + F₆(R₇) + K₆` and `R₅ = R₇ + F₅(L₇ + F₆(R₇) + K₆) + K₅`. -/
theorem feistel2Star6_dec_round4 (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) (p : G × G) :
    let ct := feistel2Star6 F K p
    feistel2StarState F K p 4 =
      (ct.1 + F 5 ct.2 + K 5, ct.2 + F 4 (ct.1 + F 5 ct.2 + K 5) + K 4) := by
  have h := state_prev_eq hchar F K p 4
  have h5 := feistel2Star6_dec_round5 hchar F K p
  simpa [show (4 : Fin 6).castSucc = (4 : Fin 7) from rfl,
    show (4 : Fin 6).succ = (5 : Fin 7) from rfl, h5] using h

/-- Decryption of rounds 6, 5, and 4 (repaired eq. (8), line 388):
`L₄ = R₇ + F₅(L₇ + F₆(R₇) + K₆) + K₅` and
`R₄ = L₇ + F₆(R₇) + K₆ + F₄(L₄) + K₄`. -/
theorem feistel2Star6_dec_round3 (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) (p : G × G) :
    let ct := feistel2Star6 F K p
    let L₅ := ct.1 + F 5 ct.2 + K 5
    let L₄ := ct.2 + F 4 L₅ + K 4
    feistel2StarState F K p 3 = (L₄, L₅ + F 3 L₄ + K 3) := by
  have h := state_prev_eq hchar F K p 3
  have h4 := feistel2Star6_dec_round4 hchar F K p
  simpa [show (3 : Fin 6).castSucc = (3 : Fin 7) from rfl,
    show (3 : Fin 6).succ = (4 : Fin 7) from rfl, h4] using h

/-- Exact decryption formula for `L₄` (repairing printed eq. (8), line 388, which swaps
`(L₇, R₇)` and omits `⊕ K₅`). -/
theorem feistel2Star6_dec_L4 (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) (p : G × G) :
    let ct := feistel2Star6 F K p
    (feistel2StarState F K p 3).1 = ct.2 + F 4 (ct.1 + F 5 ct.2 + K 5) + K 4 := by
  simpa using congrArg Prod.fst (feistel2Star6_dec_round3 hchar F K p)

/-- **Counterexample to printed eq. (8) (line 388)**:
Printed eq. (8) states `L₄ = L₇ ⊕ F₅(R₇ ⊕ F₆(L₇) ⊕ K₆)`, swapping `(L₇, R₇)` and omitting `K₅`.
Taking `G = BitString 1` with `Fᵢ = 0`, `K₅ = K₆ = 1` (all other `Kᵢ = 0`), and plaintext `(0, 0)`
(which satisfies `F₁(0) ⊕ 0 = 0`), we obtain `L₄ = 0` and `(L₇, R₇) = (1, 1)`, refuting both the
printed swapped eq. (8) and the unswapped variant omitting `⊕ K₅`. -/
theorem feistel2Star6_eq8_literal_counterexample :
    ∃ (F : Fin 6 → Cslib.BitString 1 → Cslib.BitString 1) (K : Fin 6 → Cslib.BitString 1)
      (p : Cslib.BitString 1 × Cslib.BitString 1),
      let ct := feistel2Star6 F K p
      (feistel2StarState F K p 3).1 ≠ ct.1 + F 4 (ct.2 + F 5 ct.1 + K 5) ∧
      (feistel2StarState F K p 3).1 ≠ ct.2 + F 4 (ct.1 + F 5 ct.2 + K 5) := by
  let one1 : Cslib.BitString 1 := fun _ ↦ true
  let F : Fin 6 → Cslib.BitString 1 → Cslib.BitString 1 := fun _ _ ↦ 0
  let K : Fin 6 → Cslib.BitString 1 := fun i ↦ if i = 4 ∨ i = 5 then one1 else 0
  refine ⟨F, K, (0, 0), ?_⟩
  have hst3 : (feistel2StarState F K (0, 0) 3).1 = 0 := by
    have h3 := congrArg Prod.fst
      (feistel2Star6_round3_of_rule F K (L₁ := 0) (R₁ := 0) (C := 0) (by simp [F]))
    simpa [F, K] using h3
  have hct : feistel2Star6 F K (0, 0) = (one1, one1) := by
    rw [feistel2Star6_eq_network]
    simp [F, K, feistel2StarNetwork_cons, feistel2StarNetwork_nil, feistel2StarRoundEquiv_apply]
  dsimp only
  rw [hst3, hct]
  constructor <;> · intro h; have h0 := congrFun h 0; simp [F, one1] at h0

/-- Differential matching value `ΔL₄` in the decryption direction (eqs. (16)–(17), lines 444–454):
`L₄ + L₄' = attackG F₅ F₆ L₇ R₇ L₇' R₇' K₆`. Note `K₅` cancels identically in the difference. -/
theorem feistel2Star6_deltaL4_dec (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) (p p' : G × G) :
    let ct := feistel2Star6 F K p
    let ct' := feistel2Star6 F K p'
    (feistel2StarState F K p 3).1 + (feistel2StarState F K p' 3).1 =
      attackG (F 4) (F 5) ct.1 ct.2 ct'.1 ct'.2 (K 5) := by
  dsimp only
  rw [feistel2Star6_dec_L4 hchar F K p, feistel2Star6_dec_L4 hchar F K p', attackG_eq]
  have hk : K 4 + K 4 = 0 := hchar _
  calc
    ((feistel2Star6 F K p).2 + F 4 ((feistel2Star6 F K p).1 + F 5 (feistel2Star6 F K p).2 + K 5) +
        K 4) +
      ((feistel2Star6 F K p').2 +
        F 4 ((feistel2Star6 F K p').1 + F 5 (feistel2Star6 F K p').2 + K 5) + K 4)
      = (feistel2Star6 F K p).2 + (feistel2Star6 F K p').2 +
          F 4 ((feistel2Star6 F K p).1 + F 5 (feistel2Star6 F K p).2 + K 5) +
          F 4 ((feistel2Star6 F K p').1 + F 5 (feistel2Star6 F K p').2 + K 5) +
          (K 4 + K 4) := by abel
    _ = _ := by rw [hk, add_zero]

/-- **Main Claw-Matching Theorem (Section 4.2, eqs. (10)–(17))**:
For any three plaintexts `p : Fin 3 → G × G` all satisfying `F₁(L₁^(i)) ⊕ R₁^(i) = C`, with
corresponding 6-round ciphertexts `ct i = feistel2Star6 F K (p i)`, the true subkey pair
`(K₂', K₆)` is a 2-equation claw of `(f₁, f₂)` and `(g₁, g₂)`. -/
theorem feistel2Star6_subkeys_form_multi_claw (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) (C : G) (p : Fin 3 → G × G)
    (hrule : ∀ i : Fin 3, F 0 (p i).1 + (p i).2 = C) :
    let ct := fun i ↦ feistel2Star6 F K (p i)
    let fs : Fin 2 → G → G := ![attackF (F 2) (p 0).1 (p 1).1, attackF (F 2) (p 0).1 (p 2).1]
    let gs : Fin 2 → G → G :=
      ![attackG (F 4) (F 5) (ct 0).1 (ct 0).2 (ct 1).1 (ct 1).2,
        attackG (F 4) (F 5) (ct 0).1 (ct 0).2 (ct 2).1 (ct 2).2]
    IsMultiClaw fs gs (equivSubkey2 F K C) (K 5) := by
  intro ct fs gs
  rw [isMultiClaw_iff]
  intro i
  fin_cases i
  · change attackF (F 2) (p 0).1 (p 1).1 (equivSubkey2 F K C) =
      attackG (F 4) (F 5) (ct 0).1 (ct 0).2 (ct 1).1 (ct 1).2 (K 5)
    rw [← feistel2Star6_deltaL4_enc hchar F K (hrule 0) (hrule 1),
      feistel2Star6_deltaL4_dec hchar F K (p 0) (p 1)]
  · change attackF (F 2) (p 0).1 (p 2).1 (equivSubkey2 F K C) =
      attackG (F 4) (F 5) (ct 0).1 (ct 0).2 (ct 2).1 (ct 2).2 (K 5)
    rw [← feistel2Star6_deltaL4_enc hchar F K (hrule 0) (hrule 2),
      feistel2Star6_deltaL4_dec hchar F K (p 0) (p 2)]

/-! #### Repaired `K₅` matching equation (eq. (18)), `K₄` and `K₁ ⊕ K₃` recovery -/

/-- Repaired decryption-side `K₅` matching function (Section 4.2, eq. (18) with `(L₇, R₇)`
aligned to eq. (1) and eqs. (12)–(13)):
`L₇ + L₇' + F₆(R₇) + F₆(R₇') + F₄(R₇ + x + F₅(L₇ + K₆ + F₆(R₇)))`
`+ F₄(R₇' + x + F₅(L₇' + K₆ + F₆(R₇')))`. -/
def k5MatchFn (F₄ F₅ F₆ : G → G) (L₇ R₇ L₇' R₇' K₆ x : G) : G :=
  L₇ + L₇' + F₆ R₇ + F₆ R₇' +
    F₄ (R₇ + x + F₅ (L₇ + K₆ + F₆ R₇)) +
    F₄ (R₇' + x + F₅ (L₇' + K₆ + F₆ R₇'))

/-- **Repaired `K₅` matching identity (Section 4.2, eq. (18))**:
For any two plaintexts on the coset `F₁(L₁) ⊕ R₁ = C`, the true subkey `K₅` (`K 4`) satisfies
`k5MatchFn F₄ F₅ F₆ L₇ R₇ L₇' R₇' K₆ K₅ = L₁ ⊕ L₁'`. -/
theorem feistel2Star6_k5_match (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) {L₁ R₁ L₁' R₁' C : G}
    (h1 : F 0 L₁ + R₁ = C) (h2 : F 0 L₁' + R₁' = C) :
    let ct := feistel2Star6 F K (L₁, R₁)
    let ct' := feistel2Star6 F K (L₁', R₁')
    k5MatchFn (F 3) (F 4) (F 5) ct.1 ct.2 ct'.1 ct'.2 (K 5) (K 4) = L₁ + L₁' := by
  dsimp only
  have hr3_enc1 := congrArg Prod.snd (feistel2Star6_round3_of_rule F K h1)
  have hr3_enc2 := congrArg Prod.snd (feistel2Star6_round3_of_rule F K h2)
  have hr3_dec1 := congrArg Prod.snd (feistel2Star6_dec_round3 hchar F K (L₁, R₁))
  have hr3_dec2 := congrArg Prod.snd (feistel2Star6_dec_round3 hchar F K (L₁', R₁'))
  dsimp only at hr3_enc1 hr3_enc2 hr3_dec1 hr3_dec2
  have heq1 : (feistel2Star6 F K (L₁, R₁)).1 + F 5 (feistel2Star6 F K (L₁, R₁)).2 + K 5 +
      F 3 ((feistel2Star6 F K (L₁, R₁)).2 +
        F 4 ((feistel2Star6 F K (L₁, R₁)).1 + F 5 (feistel2Star6 F K (L₁, R₁)).2 + K 5) + K 4) +
      K 3 = L₁ + equivSubkey2 F K C := hr3_dec1.symm.trans hr3_enc1
  have heq2 : (feistel2Star6 F K (L₁', R₁')).1 + F 5 (feistel2Star6 F K (L₁', R₁')).2 + K 5 +
      F 3 ((feistel2Star6 F K (L₁', R₁')).2 +
        F 4 ((feistel2Star6 F K (L₁', R₁')).1 + F 5 (feistel2Star6 F K (L₁', R₁')).2 + K 5) + K 4) +
      K 3 = L₁' + equivSubkey2 F K C := hr3_dec2.symm.trans hr3_enc2
  have hsum := congrArg₂ (· + ·) heq1 heq2
  have hk5 : K 5 + K 5 = 0 := hchar _
  have hk3 : K 3 + K 3 = 0 := hchar _
  have hk2p : equivSubkey2 F K C + equivSubkey2 F K C = 0 := hchar _
  have harg1 : (feistel2Star6 F K (L₁, R₁)).2 + K 4 +
      F 4 ((feistel2Star6 F K (L₁, R₁)).1 + K 5 + F 5 (feistel2Star6 F K (L₁, R₁)).2) =
      (feistel2Star6 F K (L₁, R₁)).2 +
        F 4 ((feistel2Star6 F K (L₁, R₁)).1 + F 5 (feistel2Star6 F K (L₁, R₁)).2 + K 5) +
        K 4 := by
    rw [add_right_comm _ (K 4), add_right_comm _ (K 5)]
  have harg2 : (feistel2Star6 F K (L₁', R₁')).2 + K 4 +
      F 4 ((feistel2Star6 F K (L₁', R₁')).1 + K 5 + F 5 (feistel2Star6 F K (L₁', R₁')).2) =
      (feistel2Star6 F K (L₁', R₁')).2 +
        F 4 ((feistel2Star6 F K (L₁', R₁')).1 + F 5 (feistel2Star6 F K (L₁', R₁')).2 + K 5) +
        K 4 := by
    rw [add_right_comm _ (K 4), add_right_comm _ (K 5)]
  simp only [k5MatchFn, harg1, harg2]
  have hLHS :
      (feistel2Star6 F K (L₁, R₁)).1 + (feistel2Star6 F K (L₁', R₁')).1 +
        F 5 (feistel2Star6 F K (L₁, R₁)).2 + F 5 (feistel2Star6 F K (L₁', R₁')).2 +
        F 3 ((feistel2Star6 F K (L₁, R₁)).2 +
          F 4 ((feistel2Star6 F K (L₁, R₁)).1 + F 5 (feistel2Star6 F K (L₁, R₁)).2 + K 5) + K 4) +
        F 3 ((feistel2Star6 F K (L₁', R₁')).2 +
          F 4 ((feistel2Star6 F K (L₁', R₁')).1 + F 5 (feistel2Star6 F K (L₁', R₁')).2 + K 5) +
            K 4) =
      ((feistel2Star6 F K (L₁, R₁)).1 + F 5 (feistel2Star6 F K (L₁, R₁)).2 + K 5 +
        F 3 ((feistel2Star6 F K (L₁, R₁)).2 +
          F 4 ((feistel2Star6 F K (L₁, R₁)).1 + F 5 (feistel2Star6 F K (L₁, R₁)).2 + K 5) + K 4) +
        K 3) +
      ((feistel2Star6 F K (L₁', R₁')).1 + F 5 (feistel2Star6 F K (L₁', R₁')).2 + K 5 +
        F 3 ((feistel2Star6 F K (L₁', R₁')).2 +
          F 4 ((feistel2Star6 F K (L₁', R₁')).1 + F 5 (feistel2Star6 F K (L₁', R₁')).2 + K 5) +
            K 4) +
        K 3) := by
    have : (K 5 + K 5) + (K 3 + K 3) = 0 := by rw [hk5, hk3, add_zero]
    calc
      _ = _ + ((K 5 + K 5) + (K 3 + K 3)) := by rw [this, add_zero]
      _ = _ := by abel
  have hRHS : (L₁ + equivSubkey2 F K C) + (L₁' + equivSubkey2 F K C) = L₁ + L₁' := by
    calc
      _ = (L₁ + L₁') + (equivSubkey2 F K C + equivSubkey2 F K C) := by abel
      _ = L₁ + L₁' := by rw [hk2p, add_zero]
  rw [hLHS, hsum, hRHS]

/-- **Counterexample to printed swapped eq. (18) (lines 464–469)**:
Printed eq. (18) swaps `L₇` and `R₇` relative to eq. (1) and eqs. (12)–(13). Taking `Fᵢ = 0`,
`K = 0`, plaintexts `(0, 0)` and `(1, 0)` (both satisfying `F₁(L₁) ⊕ R₁ = 0`), we obtain
`L₇ = 0, R₇ = 0` and `L₇' = 1, R₇' = 0`, so the printed swapped expression evaluates to
`R₇ ⊕ R₇' = 0 ≠ 1 = L₁ ⊕ L₁'`. -/
theorem feistel2Star6_eq18_literal_counterexample :
    ∃ (F : Fin 6 → Cslib.BitString 1 → Cslib.BitString 1) (K : Fin 6 → Cslib.BitString 1)
      (L₁ R₁ L₁' R₁' C : Cslib.BitString 1),
      F 0 L₁ + R₁ = C ∧ F 0 L₁' + R₁' = C ∧
      let ct := feistel2Star6 F K (L₁, R₁)
      let ct' := feistel2Star6 F K (L₁', R₁')
      k5MatchFn (F 3) (F 4) (F 5) ct.2 ct.1 ct'.2 ct'.1 (K 5) (K 4) ≠ L₁ + L₁' := by
  let one1 : Cslib.BitString 1 := fun _ ↦ true
  let F : Fin 6 → Cslib.BitString 1 → Cslib.BitString 1 := fun _ _ ↦ 0
  let K : Fin 6 → Cslib.BitString 1 := fun _ ↦ 0
  refine ⟨F, K, 0, 0, one1, 0, 0, by simp [F], by simp [F], ?_⟩
  have hct1 : feistel2Star6 F K (0, 0) = (0, 0) := by
    rw [feistel2Star6_eq_network]
    simp [F, K, feistel2StarNetwork_cons, feistel2StarNetwork_nil, feistel2StarRoundEquiv_apply]
  have hct2 : feistel2Star6 F K (one1, 0) = (one1, 0) := by
    rw [feistel2Star6_eq_network]
    simp [F, K, feistel2StarNetwork_cons, feistel2StarNetwork_nil, feistel2StarRoundEquiv_apply]
  dsimp only
  rw [hct1, hct2]
  intro h
  have h0 := congrFun h 0
  simp [F, K, one1, k5MatchFn] at h0

/-- **Direct algebraic recovery of `K₄` (`K 3`)**: once `(K₂', K₆, K₅)` are known, `K₄` is
uniquely determined in `O(1)` operations from a single pair `(L₁, R₁) ↦ (L₇, R₇)`. -/
theorem feistel2Star6_k4_direct (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) {L₁ R₁ C : G}
    (hrule : F 0 L₁ + R₁ = C) :
    let ct := feistel2Star6 F K (L₁, R₁)
    let L₅ := ct.1 + F 5 ct.2 + K 5
    let L₄ := ct.2 + F 4 L₅ + K 4
    L₅ + F 3 L₄ + L₁ + equivSubkey2 F K C = K 3 := by
  dsimp only
  have henc := congrArg Prod.snd (feistel2Star6_round3_of_rule F K hrule)
  have hdec := congrArg Prod.snd (feistel2Star6_dec_round3 hchar F K (L₁, R₁))
  dsimp only at henc hdec
  have heq := hdec.symm.trans henc
  have hcancel : (L₁ + equivSubkey2 F K C) + (L₁ + equivSubkey2 F K C) = 0 := hchar _
  have hk3 : K 3 + K 3 = 0 := hchar _
  calc
    (feistel2Star6 F K (L₁, R₁)).1 + F 5 (feistel2Star6 F K (L₁, R₁)).2 + K 5 +
        F 3 ((feistel2Star6 F K (L₁, R₁)).2 +
          F 4 ((feistel2Star6 F K (L₁, R₁)).1 + F 5 (feistel2Star6 F K (L₁, R₁)).2 + K 5) + K 4) +
        L₁ + equivSubkey2 F K C
      = ((feistel2Star6 F K (L₁, R₁)).1 + F 5 (feistel2Star6 F K (L₁, R₁)).2 + K 5 +
          F 3 ((feistel2Star6 F K (L₁, R₁)).2 +
            F 4 ((feistel2Star6 F K (L₁, R₁)).1 + F 5 (feistel2Star6 F K (L₁, R₁)).2 + K 5) + K 4) +
          K 3) + (L₁ + equivSubkey2 F K C) + K 3 := by
        calc _ = _ + (K 3 + K 3) := by rw [hk3, add_zero]
          _ = _ := by abel
    _ = (L₁ + equivSubkey2 F K C) + (L₁ + equivSubkey2 F K C) + K 3 := by rw [heq]
    _ = K 3 := by rw [hcancel, zero_add]

/-- Table 2 `ΔL₂ = 0` matching check: for any two plaintexts on `F₁(L₁) ⊕ R₁ = C`, `L₂ = L₂'`,
so `L₄ + F₃(R₄) = L₄' + F₃(R₄')` (which depends only on `K₄, K₅, K₆` from decryption). -/
theorem feistel2Star6_deltaL2_zero (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) {L₁ R₁ L₁' R₁' C : G}
    (h1 : F 0 L₁ + R₁ = C) (h2 : F 0 L₁' + R₁' = C) :
    (feistel2StarState F K (L₁, R₁) 1).1 + (feistel2StarState F K (L₁', R₁') 1).1 = 0 ∧
    (feistel2StarState F K (L₁, R₁) 3).1 + F 2 (feistel2StarState F K (L₁, R₁) 3).2 =
      (feistel2StarState F K (L₁', R₁') 3).1 + F 2 (feistel2StarState F K (L₁', R₁') 3).2 := by
  refine ⟨?_, ?_⟩
  · rw [feistel2Star6_round1_of_rule F K h1, feistel2Star6_round1_of_rule F K h2]
    exact hchar _
  · rw [feistel2Star6_round3_of_rule F K h1, feistel2Star6_round3_of_rule F K h2]
    dsimp only
    have hf1 : F 2 (L₁ + equivSubkey2 F K C) + F 2 (L₁ + equivSubkey2 F K C) = 0 := hchar _
    have hf2 : F 2 (L₁' + equivSubkey2 F K C) + F 2 (L₁' + equivSubkey2 F K C) = 0 := hchar _
    calc
      F 2 (L₁ + equivSubkey2 F K C) + C + K 0 + K 2 + F 2 (L₁ + equivSubkey2 F K C)
        = (F 2 (L₁ + equivSubkey2 F K C) + F 2 (L₁ + equivSubkey2 F K C)) + (C + K 0 + K 2) := by
          abel
      _ = C + K 0 + K 2 := by rw [hf1, zero_add]
      _ = (F 2 (L₁' + equivSubkey2 F K C) + F 2 (L₁' + equivSubkey2 F K C)) + (C + K 0 + K 2) := by
          rw [hf2, zero_add]
      _ = _ := by abel

/-- **Direct algebraic recovery of `K₁ ⊕ K₃`**: once `(K₂', K₆, K₅)` are known, `K₁ + K₃` is
uniquely determined in `O(1)` operations from a single pair `(L₁, R₁) ↦ (L₇, R₇)`. -/
theorem feistel2Star6_k1_xor_k3_direct (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) {L₁ R₁ C : G}
    (hrule : F 0 L₁ + R₁ = C) :
    let ct := feistel2Star6 F K (L₁, R₁)
    let L₄ := ct.2 + F 4 (ct.1 + F 5 ct.2 + K 5) + K 4
    L₄ + F 2 (L₁ + equivSubkey2 F K C) + C = K 0 + K 2 := by
  dsimp only
  have henc := congrArg Prod.fst (feistel2Star6_round3_of_rule F K hrule)
  have hdec := feistel2Star6_dec_L4 hchar F K (L₁, R₁)
  dsimp only at henc hdec
  rw [← hdec, henc]
  have hf : F 2 (L₁ + equivSubkey2 F K C) + F 2 (L₁ + equivSubkey2 F K C) = 0 := hchar _
  have hc : C + C = 0 := hchar _
  calc
    F 2 (L₁ + equivSubkey2 F K C) + C + K 0 + K 2 + F 2 (L₁ + equivSubkey2 F K C) + C
      = (F 2 (L₁ + equivSubkey2 F K C) + F 2 (L₁ + equivSubkey2 F K C)) + (C + C) +
          (K 0 + K 2) := by
        abel
    _ = K 0 + K 2 := by rw [hf, hc, zero_add, zero_add]

/-! #### Information-theoretic non-identifiability on a single coset & 4-pair repair -/

/-- One-parameter coset key-equivalence map `Φ_δ(K)`: shifts `K₁` and `K₃` by `δ` and adjusts
`K₂` by `F₂(K₁ + C) + F₂(K₁ + δ + C)` so that `K₂'` and `K₁ + K₃` are preserved. -/
def cosetEquivKeys (F : Fin 6 → G → G) (K : Fin 6 → G) (C δ : G) : Fin 6 → G
  | ⟨0, _⟩ => K 0 + δ
  | ⟨1, _⟩ => K 1 + F 1 (K 0 + C) + F 1 (K 0 + δ + C)
  | ⟨2, _⟩ => K 2 + δ
  | ⟨3, _⟩ => K 3
  | ⟨4, _⟩ => K 4
  | ⟨5, _⟩ => K 5

/-- **Exact Coset Key-Equivalence Theorem**:
For ANY shift `δ : G` and ANY plaintext `(L₁, R₁)` satisfying `F₁(L₁) ⊕ R₁ = C`, the modified
subkey schedule `cosetEquivKeys F K C δ` produces the **exact same 6-round Feistel-2* ciphertext**
as `K`. -/
theorem feistel2Star6_coset_key_equiv (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) (C δ : G) {L₁ R₁ : G}
    (hrule : F 0 L₁ + R₁ = C) :
    feistel2Star6 F (cosetEquivKeys F K C δ) (L₁, R₁) = feistel2Star6 F K (L₁, R₁) := by
  have hk2p : equivSubkey2 F (cosetEquivKeys F K C δ) C = equivSubkey2 F K C := by
    simp only [equivSubkey2_eq, equivSubkey1_eq, cosetEquivKeys]
    have h1 : F 1 (K 0 + δ + C) + F 1 (K 0 + δ + C) = 0 := hchar _
    calc
      F 1 (K 0 + δ + C) + (K 1 + F 1 (K 0 + C) + F 1 (K 0 + δ + C))
        = (F 1 (K 0 + δ + C) + F 1 (K 0 + δ + C)) + (F 1 (K 0 + C) + K 1) := by abel
      _ = F 1 (K 0 + C) + K 1 := by rw [h1, zero_add]
  have hst3 : feistel2StarState F (cosetEquivKeys F K C δ) (L₁, R₁) 3 =
      feistel2StarState F K (L₁, R₁) 3 := by
    rw [feistel2Star6_round3_of_rule F (cosetEquivKeys F K C δ) hrule,
      feistel2Star6_round3_of_rule F K hrule, hk2p]
    ext
    · simp only [cosetEquivKeys]
      have hd : δ + δ = 0 := hchar _
      calc
        F 2 (L₁ + equivSubkey2 F K C) + C + (K 0 + δ) + (K 2 + δ)
          = F 2 (L₁ + equivSubkey2 F K C) + C + K 0 + K 2 + (δ + δ) := by abel
        _ = _ := by rw [hd, add_zero]
    · rfl
  -- Rounds 4, 5, 6 use identical keys `K 3, K 4, K 5`.
  have hst4 : feistel2StarState F (cosetEquivKeys F K C δ) (L₁, R₁) 4 =
      feistel2StarState F K (L₁, R₁) 4 := by
    rw [show (4 : Fin 7) = (3 : Fin 6).succ from rfl, feistel2StarState_succ,
      feistel2StarState_succ, show (3 : Fin 6).castSucc = (3 : Fin 7) from rfl, hst3]
    rfl
  have hst5 : feistel2StarState F (cosetEquivKeys F K C δ) (L₁, R₁) 5 =
      feistel2StarState F K (L₁, R₁) 5 := by
    rw [show (5 : Fin 7) = (4 : Fin 6).succ from rfl, feistel2StarState_succ,
      feistel2StarState_succ, show (4 : Fin 6).castSucc = (4 : Fin 7) from rfl, hst4]
    rfl
  have hst6 : feistel2StarState F (cosetEquivKeys F K C δ) (L₁, R₁) 6 =
      feistel2StarState F K (L₁, R₁) 6 := by
    rw [show (6 : Fin 7) = (5 : Fin 6).succ from rfl, feistel2StarState_succ,
      feistel2StarState_succ, show (5 : Fin 6).castSucc = (5 : Fin 7) from rfl, hst5]
    rfl
  rw [← feistel2StarState_last, ← feistel2StarState_last, hst6]

/-- **Information-Theoretic Non-Identifiability from Single-Coset Queries**:
Over any nontrivial exponent-2 group `G`, no collection of plaintext-ciphertext pairs (in
particular, not 3 pairs as claimed in the abstract and Section 4.2) restricted to the single
coset `F₁(L₁) ⊕ R₁ = C` can uniquely identify all 6 subkeys `(K₁, ..., K₆)`. -/
theorem feistel2Star6_single_coset_nonidentifiable (hchar : ∀ x : G, x + x = 0)
    [Nontrivial G] (F : Fin 6 → G → G) (K : Fin 6 → G) (C : G) :
    ∃ K' : Fin 6 → G, K' ≠ K ∧
      ∀ (L₁ R₁ : G), F 0 L₁ + R₁ = C →
        feistel2Star6 F K' (L₁, R₁) = feistel2Star6 F K (L₁, R₁) := by
  obtain ⟨δ, hδ⟩ := exists_ne (0 : G)
  refine ⟨cosetEquivKeys F K C δ, ?_, fun L₁ R₁ h ↦ feistel2Star6_coset_key_equiv hchar F K C δ h⟩
  intro heq
  have h0 : K 0 + δ = K 0 := congrFun heq 0
  exact hδ (by simpa using add_left_cancel (h0.trans (add_zero (K 0)).symm))

/-- **Degeneracy of Table 2's `ΔL₁` test on `F₁(L₁) ⊕ R₁ = C`**:
Given true `(K₄, K₅, K₆)` (so `L₄, R₄` are known), for EVERY candidate `x : G` for `K₃`, the
decrypted `L₂(x) = L₄ ⊕ F₃(R₄) ⊕ x` values of two plaintexts on the same coset `C` are equal,
so `ΔL₁(x) = R₄ ⊕ R₄' ⊕ F₂(L₂(x)) ⊕ F₂(L₂'(x)) = L₁ ⊕ L₁'` holds tautologically for ALL `x : G`. -/
theorem feistel2Star6_deltaL1_tautology (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) {L₁ R₁ L₁' R₁' C : G}
    (h1 : F 0 L₁ + R₁ = C) (h2 : F 0 L₁' + R₁' = C) (x : G) :
    let st := feistel2StarState F K (L₁, R₁) 3
    let st' := feistel2StarState F K (L₁', R₁') 3
    let L₂x := st.1 + F 2 st.2 + x
    let L₂x' := st'.1 + F 2 st'.2 + x
    L₂x = L₂x' ∧ (st.2 + st'.2 + F 1 L₂x + F 1 L₂x' = L₁ + L₁') := by
  have hL2 : (feistel2StarState F K (L₁, R₁) 3).1 + F 2 (feistel2StarState F K (L₁, R₁) 3).2 =
      (feistel2StarState F K (L₁', R₁') 3).1 + F 2 (feistel2StarState F K (L₁', R₁') 3).2 :=
    (feistel2Star6_deltaL2_zero hchar F K h1 h2).2
  refine ⟨by rw [hL2], ?_⟩
  rw [hL2]
  rw [feistel2Star6_round3_of_rule F K h1, feistel2Star6_round3_of_rule F K h2]
  dsimp only
  have hk2p : equivSubkey2 F K C + equivSubkey2 F K C = 0 := hchar _
  calc
    L₁ + equivSubkey2 F K C + (L₁' + equivSubkey2 F K C) +
        F 1 ((F 2 (L₁' + equivSubkey2 F K C) + C + K 0 + K 2) +
          F 2 (L₁' + equivSubkey2 F K C) + x) +
        F 1 ((F 2 (L₁' + equivSubkey2 F K C) + C + K 0 + K 2) +
          F 2 (L₁' + equivSubkey2 F K C) + x)
      = (L₁ + L₁') + (equivSubkey2 F K C + equivSubkey2 F K C) +
          (F 1 ((F 2 (L₁' + equivSubkey2 F K C) + C + K 0 + K 2) +
            F 2 (L₁' + equivSubkey2 F K C) + x) +
          F 1 ((F 2 (L₁' + equivSubkey2 F K C) + C + K 0 + K 2) +
            F 2 (L₁' + equivSubkey2 F K C) + x)) := by abel
    _ = L₁ + L₁' := by
        have hf' : F 1 ((F 2 (L₁' + equivSubkey2 F K C) + C + K 0 + K 2) +
            F 2 (L₁' + equivSubkey2 F K C) + x) +
          F 1 ((F 2 (L₁' + equivSubkey2 F K C) + C + K 0 + K 2) +
            F 2 (L₁' + equivSubkey2 F K C) + x) = 0 := hchar _
        rw [hk2p, hf', add_zero, add_zero]

/-- **Repaired 4th-pair `K₁` recovery equation**:
Given one additional plaintext-ciphertext pair `(L₁⁽⁴⁾, R₁⁽⁴⁾) ↦ (L₇⁽⁴⁾, R₇⁽⁴⁾)` with
`C' := F₁(L₁⁽⁴⁾) ⊕ R₁⁽⁴⁾` (in particular `C' ≠ C`), decrypting 3 rounds with the already-recovered
`(K₄, K₅, K₆)` yields `R₄⁽⁴⁾`, and `K₁` satisfies
`F₂(C' ⊕ K₁) ⊕ F₂(C ⊕ K₁) = R₄⁽⁴⁾ ⊕ L₁⁽⁴⁾ ⊕ K₂'`. -/
theorem feistel2Star6_fourth_pair_k1_eq (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) (C L₁' R₁' : G) :
    let ct := feistel2Star6 F K (L₁', R₁')
    let L₅ := ct.1 + F 5 ct.2 + K 5
    let L₄ := ct.2 + F 4 L₅ + K 4
    let R₄ := L₅ + F 3 L₄ + K 3
    let C' := F 0 L₁' + R₁'
    F 1 (C' + K 0) + F 1 (C + K 0) = R₄ + L₁' + equivSubkey2 F K C := by
  dsimp only
  have hdec := congrArg Prod.snd (feistel2Star6_dec_round3 hchar F K (L₁', R₁'))
  have henc := congrArg Prod.snd (feistel2Star6_round3_of_rule F K (C := F 0 L₁' + R₁') rfl)
  dsimp only at hdec henc
  have hR4 : (feistel2Star6 F K (L₁', R₁')).1 + F 5 (feistel2Star6 F K (L₁', R₁')).2 + K 5 +
      F 3 ((feistel2Star6 F K (L₁', R₁')).2 +
        F 4 ((feistel2Star6 F K (L₁', R₁')).1 + F 5 (feistel2Star6 F K (L₁', R₁')).2 + K 5) + K 4) +
      K 3 = L₁' + equivSubkey2 F K (F 0 L₁' + R₁') := hdec.symm.trans henc
  rw [hR4]
  simp only [equivSubkey2_eq, equivSubkey1_eq]
  have hL : L₁' + L₁' = 0 := hchar _
  have hK1 : K 1 + K 1 = 0 := hchar _
  calc
    F 1 (F 0 L₁' + R₁' + K 0) + F 1 (C + K 0)
      = F 1 (K 0 + (F 0 L₁' + R₁')) + F 1 (K 0 + C) := by rw [add_comm (F 0 L₁' + R₁'), add_comm C]
    _ = F 1 (K 0 + (F 0 L₁' + R₁')) + F 1 (K 0 + C) + (L₁' + L₁') + (K 1 + K 1) := by
        rw [hL, hK1, add_zero, add_zero]
    _ = L₁' + (F 1 (K 0 + (F 0 L₁' + R₁')) + K 1) + L₁' + (F 1 (K 0 + C) + K 1) := by abel

/-- **Direct algebraic reconstruction of `K₂` and `K₃` from `(K₂', K₁ ⊕ K₃, K₁)`**:
once `K₁` is recovered, `K₂ = K₂' ⊕ F₂(K₁ ⊕ C)` and `K₃ = (K₁ ⊕ K₃) ⊕ K₁`. -/
theorem feistel2Star6_recover_k2_k3 (hchar : ∀ x : G, x + x = 0)
    (F : Fin 6 → G → G) (K : Fin 6 → G) (C : G) :
    equivSubkey2 F K C + F 1 (K 0 + C) = K 1 ∧ (K 0 + K 2) + K 0 = K 2 := by
  refine ⟨?_, ?_⟩
  · simp only [equivSubkey2_eq, equivSubkey1_eq]
    have h1 : F 1 (K 0 + C) + F 1 (K 0 + C) = 0 := hchar _
    calc
      F 1 (K 0 + C) + K 1 + F 1 (K 0 + C)
        = (F 1 (K 0 + C) + F 1 (K 0 + C)) + K 1 := by abel
      _ = K 1 := by rw [h1, zero_add]
  · exact add_self_cancel hchar (K 0) (K 2)

end AlgebraicAttack

/-! ### Grover subkey-recovery stage (Section 2.4 & Section 4.2, lines 470–502) -/

section GroverSubkeyRecovery

/-- **Grover subkey recovery (Section 4.2, lines 470–502)** directly via
`Cslib.Quantum.grover_success`:
For any half-block bit width `m ≥ 1` (`N = 2^m ≥ 2`) and any Boolean checking predicate
`B : BitString m → Bool` that uniquely marks the target subkey `kStar : BitString m`,
Grover's algorithm (`Cslib.Quantum.grover (2 ^ m)`) recovers `kStar` with success probability
at least `1 - 2^{-m}` in `T = ⌊π / (4 * groverAngle (2^m))⌋₊ ≤ (π / 4) * 2^{m/2}` queries
(i.e. `≤ (π / 4) * 2^{n/4}` for block size `n = 2m`, repairing the printed `√(2^n)` typo at
line 500). -/
theorem feistel2Star6_grover_subkey_recovery {m : ℕ} (hm : 1 ≤ m)
    (B : Cslib.BitString m → Bool) (kStar : Cslib.BitString m)
    (huniq : ∀ x : Cslib.BitString m, B x = true ↔ x = kStar) :
    let N := 2 ^ m
    let idx := Cslib.BitString.equivFin m kStar
    let oracle : Fin N → Bool := fun i ↦ B ((Cslib.BitString.equivFin m).symm i)
    let T := ⌊Real.pi / (4 * groverAngle N)⌋₊
    1 - ((2 : ℝ) ^ m)⁻¹ ≤ regProb (run (grover N) (uniform N) oracle T) idx ∧
      (T : ℝ) ≤ Real.pi * (2 : ℝ) ^ ((m : ℝ) / 2) / 4 := by
  intro N idx oracle T
  have hN : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    simpa [N] using this
  have horacle : oracle = marked idx := by
    funext i
    simp only [oracle, marked, idx]
    by_cases h : i = Cslib.BitString.equivFin m kStar
    · subst h
      simp [(huniq kStar).mpr rfl]
    · have hne : (Cslib.BitString.equivFin m).symm i ≠ kStar := by
        intro heq
        exact h ((Equiv.symm_apply_eq _).mp heq)
      have hfalse : B ((Cslib.BitString.equivFin m).symm i) = false := by
        cases hb : B ((Cslib.BitString.equivFin m).symm i)
        · rfl
        · exact False.elim (hne ((huniq _).mp hb))
      simp [h, hfalse]
  rw [horacle]
  have hgrover := grover_success hN idx
  have hsqrt : Real.sqrt (N : ℝ) = (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    simp only [N, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · simpa [N, T] using hgrover.1
  · simpa [T, hsqrt] using hgrover.2

end GroverSubkeyRecovery

/-! ### Section 5 & Table 3: Asymptotic complexity analysis -/

section ComplexityAnalysis

/-- Exact closed form of `feistelAttackQubits (2 * m)` for even block size `n = 2 * m`:
`(3 * n + 2) * 2^(n / 3) + (4 * n + 4)`. -/
theorem feistelAttackQubits_even (m : ℕ) :
    feistelAttackQubits (2 * m) =
      (6 * (m : ℝ) + 2) * (2 : ℝ) ^ ((2 * (m : ℝ)) / 3) + (8 * (m : ℝ) + 4) := by
  simp only [feistelAttackQubits_eq, algo3Qubits_eq, Nat.mul_div_right m (by norm_num : 0 < 2)]
  push_cast
  ring

/-- `feistelAttackQubits n = Θ(n * 2^(n / 3))` (Table 3 and Section 5, line 620). -/
theorem feistelAttackQubits_isTheta :
    feistelAttackQubits =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 3)) := by
  refine ⟨IsBigO.of_bound 12 ?_, IsBigO.of_bound 1 ?_⟩
  · rw [Filter.eventually_atTop]
    refine ⟨4, fun n hn ↦ ?_⟩
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hdiv : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have hnn : 0 ≤ feistelAttackQubits n := by
      simp only [feistelAttackQubits_eq, algo3Qubits_eq]; positivity
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    simp only [feistelAttackQubits_eq, algo3Qubits_eq]
    nlinarith [hdiv, hpow, hnR]
  · rw [Filter.eventually_atTop]
    refine ⟨4, fun n hn ↦ ?_⟩
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) := by positivity
    have hdiv : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n / 2) + 1 := by omega
      have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hnn : 0 ≤ feistelAttackQubits n := by
      simp only [feistelAttackQubits_eq, algo3Qubits_eq]; positivity
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    simp only [feistelAttackQubits_eq, algo3Qubits_eq]
    nlinarith [hdiv, hpow, hnR]

/-- **Refutation of the `O(n)` qubit remark (lines 83 and 502)**:
`feistelAttackQubits` is `Θ(n * 2^(n / 3))` (as stated in lines 334, 457, 620, and Table 3),
and is NOT `O(n)`. -/
theorem feistelAttackQubits_not_isBigO_linear :
    ¬ (feistelAttackQubits =O[atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  -- Choose `n = 3 * k` sufficiently large so `2^k > max C 0 + 1`.
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 0 + 1)
  set n : ℕ := max (max N₀ 4) (3 * k)
  have h1 := hN₀ n (le_trans (le_max_left _ _) (le_max_left _ _))
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn3k : 3 * k ≤ n := le_max_right _ _
  have hpow_ge : (k : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 3) := by
    have hk_lt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((n : ℝ) / 3) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (3 * k : ℝ) ≤ n := by exact_mod_cast hn3k
      linarith
    linarith
  have hnn : 0 ≤ feistelAttackQubits n := by
    simp only [feistelAttackQubits_eq, algo3Qubits_eq]; positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg n)] at h1
  have hdiv : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
    have : n ≤ 2 * (n / 2) + 1 := by omega
    have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hlb : (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 3) ≤ feistelAttackQubits n := by
    simp only [feistelAttackQubits_eq, algo3Qubits_eq]
    have hp : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) := by positivity
    nlinarith [hdiv, hnR, hp]
  have hC_lt : C < (2 : ℝ) ^ ((n : ℝ) / 3) := by linarith [le_max_left C 0]
  have hn_pos : (0 : ℝ) < n := by linarith
  nlinarith

/-- Total query complexity `O(2^(n/3) + 2^(n/4)) = O(2^(n/3))` (Section 5, line 620). -/
theorem total_query_isBigO :
    (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 3) + (2 : ℝ) ^ ((n : ℝ) / 4)) =O[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 3)) := by
  refine IsBigO.of_bound 2 ?_
  rw [Filter.eventually_atTop]
  refine ⟨0, fun n _ ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hle : (2 : ℝ) ^ ((n : ℝ) / 4) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

private theorem isLittleO_two_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun n : ℕ ↦ (2 : ℝ) ^ (a * (n : ℝ))) =o[atTop] (fun n : ℕ ↦ (2 : ℝ) ^ (b * (n : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Filter.eventually_atTop]
  have hba : 0 < b - a := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / c)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K : ℝ) / (b - a))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hKlt : (K : ℝ) < (2 : ℝ) ^ ((b - a) * (n : ℝ)) := by
    have hk1 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
    have hle : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ ((b - a) * (n : ℝ)) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hnR : (N₀ : ℝ) ≤ n := by exact_mod_cast hn
      have hmul := (div_lt_iff₀ hba).mp hN₀
      nlinarith
    linarith
  have hmul_pos : 1 ≤ c * (2 : ℝ) ^ ((b - a) * (n : ℝ)) := by
    have h1 : 1 / c < (2 : ℝ) ^ ((b - a) * (n : ℝ)) := lt_trans hK hKlt
    have := (div_lt_iff₀ hc).mp h1
    linarith
  have hsplit : (2 : ℝ) ^ (b * (n : ℝ)) =
      (2 : ℝ) ^ (a * (n : ℝ)) * (2 : ℝ) ^ ((b - a) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [hsplit]
  have ha_pos : 0 ≤ (2 : ℝ) ^ (a * (n : ℝ)) := by positivity
  nlinarith

/-- **Asymptotic comparison with Yang et al.'s classical attack (Section 5, Table 3)**:
the Q1 quantum attack strictly dominates classical query (`2^(n/3) = o(n 2^(n/2))`),
memory (`2^(n/3) = o(2^(n/2))`), and qubit/bit (`n 2^(n/3) = o(n 2^(n/2))`) complexities. -/
theorem beats_yang_classical :
    ((fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 3)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2))) ∧
    ((fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 3)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 2))) ∧
    ((fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 3)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2))) := by
  have hmem : (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 3)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 2)) := by
    simpa only [div_eq_inv_mul] using
      isLittleO_two_rpow_of_lt (a := (3 : ℝ)⁻¹) (b := (2 : ℝ)⁻¹) (by norm_num)
  refine ⟨?_, hmem, ?_⟩
  · refine hmem.trans_isBigO ?_
    refine IsBigO.of_bound 1 ?_
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) by positivity]
  · exact (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO hmem

/-- **Asymptotic comparison with Ito et al.'s Q2 attack (Section 5, Table 3)**:
the Q1 attack strictly dominates Ito et al. in data complexity (`O(1) = o(2^n)`) and qubit
complexity (`n 2^(n/3) = o(n 2^n)`). -/
theorem beats_ito_data_and_qubits :
    ((fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ (2 : ℝ) ^ (n : ℝ))) ∧
    ((fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 3)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ (n : ℝ))) := by
  have h1 : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ (2 : ℝ) ^ (n : ℝ)) := by
    simpa using isLittleO_two_rpow_of_lt (a := 0) (b := 1) (by norm_num)
  have h2 : (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 3)) =o[atTop] (fun n : ℕ ↦ (2 : ℝ) ^ (n : ℝ)) := by
    simpa [div_eq_inv_mul] using isLittleO_two_rpow_of_lt (a := (3 : ℝ)⁻¹) (b := 1) (by norm_num)
  exact ⟨h1, (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO h2⟩

end ComplexityAnalysis

end Papers.arxiv_2309_13548
