# Evidential Transactions with Cyberlogic (`arXiv:2304.00060`)

Lean 4 (`v4.36.0`) formalization of Harald Ruess and Natarajan Shankar, *Evidential Transactions with Cyberlogic* (`arXiv:2304.00060`, CSL Technical Report SRI-CSL-2023-01), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Evidential Transactions with Cyberlogic*
- **Author(s)**: Harald Ruess, Natarajan Shankar
- **Copyright**: Copyright © 2023 Harald Ruess, Natarajan Shankar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.00060 (`arXiv:2304.00060`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Integration

All declarations live in `namespace Papers.arxiv_2304_00060` and directly instantiate canonical upstream structures from `Mathlib`, `Cslib`, and `CslibFrontier`:

| Mathematical component | Upstream declaration | Usage in formalization |
|---|---|---|
| Complete Heyting algebra & lax modality | `Order.Frame`, `Nucleus` (`Mathlib`) | `FrameModel`, `FrameModel.soundness`, `witness_frameModel_nonboolean` |
| Propositional connectives & inference systems | `Cslib.Logic.InferenceSystem`, `Cslib.Logic.IsIntuitionistic`, `Cslib.Logic.HasAnd`/`HasOr`/`HasImp`/`HasIff`/`HasNot` (`Cslib`) | `Formula` connective instances, `CyberlogicSequentSystem`, `CyberlogicFormulaSystem` |
| Digital signature & PKE correctness | `Cslib.Crypto.Signature.Scheme`, `Cslib.Crypto.PKE`, `Cslib.ProbComp` (`CslibFrontier`) | `crypto_attest_verify_of_sign`, `crypto_pke_recover_of_encrypt`, `witness_crypto_and_bhk` |
| Functional encryption & admissibility | `Cslib.Crypto.FE`, `Cslib.Crypto.FE.Functionality`, `Cslib.Crypto.FE.cleartext` (`CslibFrontier`) | `proofCheckFunctionality`, `fe_proof_check_correct`, `fe_proof_check_sound`, `fe_proof_check_admissible_iff`, `MIFE2` |

## Module Structure

- `Papers/arxiv_2304_00060.lean`: root umbrella importing all ten submodules.
- `Papers/arxiv_2304_00060/Syntax.lean`: multi-sorted first-order Cyberlogic terms, formulas, `Cslib.Logic` connective instances, renaming, and simultaneous substitution.
- `Papers/arxiv_2304_00060/ProofSystem.lean`: height-bounded cut-free Gentzen sequent calculus (`DerivN`, `Deriv`), full first-order cut elimination (`Deriv.cut_elimination`), consistency, disjunction and existence properties, `Cslib.Logic.InferenceSystem` instances, and all derivable Chapter 2 attestation and knowledge laws.
- `Papers/arxiv_2304_00060/Semantics.lean`: Kripke semantics (`KripkeModel`, `KripkeModel.soundness`, constant-domain Barcan validity `KripkeModel.constDom_all_attest_imp_valid`) and algebraic semantics on `Order.Frame` + `Nucleus` (`FrameModel`, `FrameModel.soundness`).
- `Papers/arxiv_2304_00060/Realizability.lean`: public/private key attestation infrastructure (`KeyPairCrypto`, `CertRealizes`), soundness bridges to `Cslib.Crypto.Signature.Scheme` and `Cslib.Crypto.PKE`, and Brouwer–Heyting–Kolmogorov realizability (`BHKInterpretation`, `bhk_soundness`).
- `Papers/arxiv_2304_00060/NonDerivability.lean`: finite Kripke countermodels for all Chapter 2 non-derivabilities, including the two converse quantifier distributivity directions.
- `Papers/arxiv_2304_00060/Expressiveness.lean`: Chapter 4 authority and direct/indirect/iterated delegation (§4.1), timed attestation, temporal operators, and Allen interval algebra (§4.2), revocable delegation with sharpness countermodels (§4.3), and nonce uniqueness (§4.4).
- `Papers/arxiv_2304_00060/HereditaryHarrop.lean`: hereditary Harrop uniform proofs (`UniformProof`, `Backchain`), Miller–Nadathur–Pfenning–Scedrov completeness (`hhIntuitionistic_iff_uniformProof`), and three-step distributed proof search (`DistributedStep`, `DistributedTrace`, `distributedTrace_sound`).
- `Papers/arxiv_2304_00060/Protocols.lean`: Chapter 3 hospital medical-records policies (Figs. 1–2, countermodel to literal `a₄`, repaired derivation, CA/HMO delegation) and Chapter 5 Needham–Schroeder uniform proof, message correspondence, non-entailment of secrecy, and inductive epistemic secrecy invariant.
- `Papers/arxiv_2304_00060/ProofPrivacy.lean`: Chapter 6 explicit proof terms (`ProofTerm`), computable proof checker (`checkProof`, `checkProof_sound`), HMO proof checker (`checkHMO`, `checkHMO_sound`, `checkHMO_complete`), functional-encryption private proof checking on `Cslib.Crypto.FE`, append-only `PolicyLog`, and two-input multi-input functional encryption (`MIFE2`).
- `Papers/arxiv_2304_00060/Witnesses.lean`: unconditional, non-degenerate intended-domain witnesses across every semantic, cryptographic, distributed-search, secrecy-invariant, and functional-encryption construction.

## Paper-to-Lean Claim Map

### Chapter 2: Cyberlogic Syntax, Sequent Calculus, Semantics, and Realizability (`main.tex:409-549`)

| Paper reference (`main.tex`) | Content | Lean declarations (`Papers.arxiv_2304_00060.*`) |
|---|---|---|
| `main.tex:409-424` | Multi-sorted formulas, `k ▷ φ`, `KB_Q(φ)`, renaming/substitution | `Signature`, `Term`, `Formula`, `Sentence`, `Formula.rename`, `Formula.subst` |
| `main.tex:425-445, 483-502` | Sequent calculus, cut elimination, consistency, DP/EP, `Cslib` instances | `DerivN`, `Deriv`, `Deriv.cut_elimination`, `Deriv.consistency`, `Deriv.disjunction_property`, `Deriv.existence_property`, `CyberlogicSequentSystem`, `CyberlogicFormulaSystem` |
| `main.tex:435-440, 487-493` | Lax attestation monad laws and distributivity | `attest_unit`, `attest_bind`, `attest_map`, `attest_absorb`, `attest_and_iff`, `attest_or_imp`, `attest_imp_imp`, `attest_all_imp`, `ex_attest_imp` |
| `main.tex:437, 440, 490-493` | Attestation non-derivabilities & quantifier converses | `not_derivable_attest_elim`, `not_derivable_attest_comm`, `not_derivable_attest_or_rev`, `not_derivable_attest_ex_imp`, `not_derivable_all_attest_imp`, `attest_ex_implies_attest_or` |
| `main.tex:454-482` | Key infrastructure, signature/PKE bridges, BHK realizability | `KeyPairCrypto`, `KeyPairCrypto.encr_realizes`, `crypto_attest_verify_of_sign`, `crypto_pke_recover_of_encrypt`, `BHKInterpretation`, `BHKInterpretation.bhk_soundness` |
| `main.tex:509-549` | Coalition knowledge laws, non-derivabilities, two-principal & critical-action policies | `know_elim`, `know_singleton_imp_attest`, `know_mono`, `know_idem`, `know_know_imp_union`, `know_comm_of_subset`, `know_comm_of_superset`, `two_principal_knowledge_policy`, `trusted_critical_policy`, `not_derivable_imp_know`, `not_derivable_attest_imp_know`, `not_derivable_know_comm`, `not_derivable_know_attest_comm` |
| `main.tex:411-445, 509-549` | Kripke and Frame–Nucleus algebraic semantics | `KripkeModel`, `KripkeModel.soundness`, `KripkeModel.constDom_all_attest_imp_valid`, `FrameModel`, `FrameModel.soundness` |

### Chapter 3 & Section 4.5: Hereditary Harrop Proof Search and Hospital Policies (`main.tex:550-693, 830-887`)

| Paper reference (`main.tex`) | Content | Lean declarations (`Papers.arxiv_2304_00060.*`) |
|---|---|---|
| `main.tex:555-580, 860-874` | Hereditary Harrop grammar, uniform proofs, MNPS completeness | `HAtom`, `HornClause`, `DFormula`, `GFormula`, `UniformProof`, `Backchain`, `UniformProof.toDeriv`, `HHIntuitionisticDeriv`, `hhIntuitionistic_iff_uniformProof` |
| `main.tex:573-579, 838-845` | Three-step distributed proof search & soundness | `DistributedGoal`, `globalPolicy`, `DistributedStep`, `DistributedTrace`, `DistributedTrace.toUniformProof`, `distributedTrace_sound` |
| `main.tex:585-655` (Fig. 1) | Hospital medical-records policies, literal `a₄` countermodel, repaired derivation | `hospitalSig`, `hospA1`–`hospA4Literal`, `hospA4Repaired`, `hospB1`–`hospC1`, `hospital_literal_not_derivable_isHospitalB`, `hospital_literal_not_derivable`, `hospital_repaired_isHospitalB`, `hospital_repaired_isPhysicianOf`, `hospital_repaired_derivable` |
| `main.tex:666-678` (Fig. 2) | CA/HMO delegation policies | `hospCA1`, `hospHMO1`, `hmo_derives_isHospital`, `ca_derives_isHospital`, `ca_authority_isHospital` |

### Chapter 4: Expressiveness (§4.1–§4.4, `main.tex:701-829`)

| Paper reference (`main.tex`) | Content | Lean declarations (`Papers.arxiv_2304_00060.*`) |
|---|---|---|
| `main.tex:701-741` (§4.1) | Authority, direct/indirect/iterated delegation, transitivity & non-symmetry | `authority`, `delegate`, `indirectDelegate`, `iteratedDelegate`, `authority_sound`, `delegate_sound`, `delegate_authority`, `delegate_trans`, `delegate_iff_indirectDelegate`, `iteratedDelegate_iff_delegate`, `iteratedDelegate_chain_sound`, `not_derivable_delegate_implies_authority`, `not_derivable_delegate_symm` |
| `main.tex:742-793` (§4.2) | Timed attestation, `past`/`curr`/`future`, temporal & Allen interval operators | `TimedConfig`, `TimedConfig.past`/`future`/`curr`/`attestAfter`/`eventuallyAttest`/`attestBeforeTime`/`attestAtTime`/`globallyAttestInterval`, `attestBeforeTime_of_trustedTimeSource`, `TimedKripkeModel`, `past_disjoint_future`, `curr_disjoint_future`, `curr_disjoint_past`, `curr_unique`, `past_mono_left`, `future_mono_right`, `globallyAttestInterval_of_during`, `TimeInterval`, `allenBefore`/`allenAfter`/`allenDuring`/`allenOverlaps`, `attestAfter_realizes_iff`, `attestBefore_realizes_iff` |
| `main.tex:795-812` (§4.3) | Fresh authority & revocable delegation with sharpness countermodels | `freshAuthority`, `revocableDelegate`, `revocableDelegate_sound`, `not_derivable_revocableDelegate_without_notRevoked`, `not_derivable_revocableDelegate_without_lt` |
| `main.tex:813-829` (§4.4) | Nonce attestations & timestamp-based uniqueness | `NonceConfig`, `NonceConfig.nonceAttest`, `NonceConfig.nonceAttestAt`, `NonceConfig.nonceUniqueness`, `nonce_distinct_of_time_ne`, `nonce_time_eq_of_eq_sem` |

### Chapter 5: Needham–Schroeder Protocol (`main.tex:889-954`)

| Paper reference (`main.tex`) | Content | Lean declarations (`Papers.arxiv_2304_00060.*`) |
|---|---|---|
| `main.tex:895-936` | Hereditary Harrop protocol encoding, 5-step uniform proof, message correspondence | `nspSig`, `nspProgram`, `nspHa`, `nsp_uniform_proof`, `nsp_derivable`, `NSPMessage`, `nspRoundMessages`, `nspRoundMessages_goals` |
| `main.tex:938-946` | Epistemic secrecy specification, non-entailment, secrecy from invariant | `nspSecrecySpec`, `nsp_not_entails_secrecy`, `nsp_secrecy_of_invariant` |

### Chapter 6: Privacy of Policies (`main.tex:955-1030`)

| Paper reference (`main.tex`) | Content | Lean declarations (`Papers.arxiv_2304_00060.*`) |
|---|---|---|
| `main.tex:570-571, 965` | Explicit proof terms & computable proof checker | `ProofTerm`, `proofTermSize`, `checkProof`, `checkProof_sound`, `checkProof_weakenAt`, `checkProof_delegate_sound` |
| `main.tex:966-975` | HMO evidence checker | `HMOBody`, `checkHMO`, `checkHMO_sound`, `checkHMO_complete` |
| `main.tex:983-1002` | Functional encryption private proof checking on `Cslib.Crypto.FE` | `proofCheckFunctionality`, `fe_proof_check_correct`, `fe_proof_check_sound`, `fe_proof_check_admissible_iff`, `fe_proof_check_cleartext_correct`, `fe_proof_check_cleartext_robust` |
| `main.tex:1003-1010` | Incremental policy maintenance via append-only hash log | `HashedCert`, `PolicyLog`, `PolicyLog.update_preserves_lookup`, `PolicyLog.policyLog_update_preserves_old_certs` |
| `main.tex:1017-1029` | Two-input multi-input functional encryption (`MIFE2`) | `MIFE2`, `MIFE2.Correct`, `MIFE2.cleartext`, `MIFE2.cleartext_correct`, `uncurriedProofCheck`, `mife_proof_check_correct`, `mife_proof_check_sound`, `mife_policy_privacy_admissible_iff` |

## Formalization Notes

During formalization of `arXiv:2304.00060`, two source statements were found to require refinement under the paper's intuitionistic lax logic and standing hypotheses; both are documented below with compiling Lean countermodels and faithful repairs:

1. **Quantifier distributivity converses (`main.tex:492-493`, `arXiv:2304.00060`)**:
   - The paper lists the equivalences `K ▷ ((∃ x : S) φ) ⇔ (∃ x : S) (K ▷ φ)` and `K ▷ ((∀ x : S) φ) ⇔ (∀ x : S) (K ▷ φ)`.
   - Both intuitionistically valid directions are proved unconditionally in `ProofSystem.lean`: `attest_all_imp` (`(K ▷ ∀ x, φ) ⇒ (∀ x, K ▷ φ)`) and `ex_attest_imp` (`(∃ x, K ▷ φ) ⇒ (K ▷ ∃ x, φ)`).
   - The existential converse `(K ▷ ∃ x, φ) ⇒ (∃ x, K ▷ φ)` is refuted on a 3-world constant-domain Kripke countermodel in `NonDerivability.lean` (`not_derivable_attest_ex_imp`). Moreover, `attest_ex_implies_attest_or` shows that assuming the existential converse over a 2-element sort implies `(K ▷ (A ∨ B)) ⇒ (K ▷ A) ∨ (K ▷ B)`, which contradicts the paper's own non-derivability claim at `main.tex:490` (`not_derivable_attest_or_rev`).
   - The universal converse `(∀ x, K ▷ φ) ⇒ (K ▷ ∀ x, φ)` is not derivable in standard varying-domain intuitionistic Kripke semantics (`not_derivable_all_attest_imp`, proved via a 3-world varying-domain countermodel), while it is semantically valid on constant-domain Kripke frames (`KripkeModel.constDom_all_attest_imp_valid`).

2. **Hospital policy rule `a₄` in Fig. 1 (`main.tex:595-596`, `arXiv:2304.00060`) vs. derivation (`main.tex:646-649`)**:
   - In Figure 1 (`main.tex:595-596`), rule `a₄` is stated with a conjunction in the first premise (`A ▷ (isHospital(Z₁) ∧ isHospital(Z₂))`) and a disjunction in the second (`(Z₁ ▷ isHospital(H)) ∨ (Z₂ ▷ isHospital(H))`), while the policy context `Γ(A)` provides only a single hospital attestation `a₁ : A ▷ isHospital(C)` and `Γ(C)` provides `c₁ : C ▷ isHospital(B)`.
   - In `Protocols.lean`, a 4-world Kripke countermodel proves that the literal Figure 1 policy set (`hospA4Literal`) entails neither `A ▷ isHospital(B)` (`hospital_literal_not_derivable_isHospitalB`) nor the target claim `A ▷ readMedRec(Alice, Peter)` (`hospital_literal_not_derivable`).
   - Swapping the two connectives (`∨` on `A`'s attestations and `∧` on `Z₁, Z₂`'s attestations, or equivalently matching the paper's own derivation subgoals `?_6, ?_7` at `main.tex:646-649`) yields `hospA4Repaired`, from which `hospital_repaired_isHospitalB`, `hospital_repaired_isPhysicianOf`, and `hospital_repaired_derivable` derive `A ▷ readMedRec(Alice, Peter)` in core Cyberlogic (bridging `a₂` and `a₃` via lax monadic bind `attest_bind`).
