# Formalization of `arXiv:2304.12900`: *SPDH-Sign: towards Efficient, Post-quantum Group-based Signatures*

Lean 4 (`v4.36.0`) formalization of **Christopher Battarbee, Delaram Kahrobaei, Ludovic Perret, and Siamak F. Shahandashti**, *SPDH-Sign: towards Efficient, Post-quantum Group-based Signatures* (`arXiv:2304.12900`).

All sound definitions, protocols, propositions, and theorems in `main.tex` are formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with **zero megatheorems** — including a complete, self-contained proof of Kuperberg's subexponential quantum hidden-shift algorithm and its reduction from SDLP (`thm:sdlp-comp`). Theorem `thm:compute-n` (`main.tex:978-984`) is false as stated for every prime $p \ge 5$ (and for $g = 1, \phi \neq 1$ at every odd prime $p$); we commit public Lean disproofs under standard Lean axioms together with the sharp divisibility/cardinality repair (no subsequent theorem in `main.tex` depends on `thm:compute-n`). Four minor formal discrepancies in `zkp-properties` (2), `thm:id-security`, `thm:sig-sec`, and `thm:sdlp-comp` are likewise documented below with compiling Lean witnesses and repairs.

## Source & Attribution

- **Title**: *SPDH-Sign: towards Efficient, Post-quantum Group-based Signatures*
- **Author(s)**: Christopher Battarbee, Delaram Kahrobaei, Ludovic Perret, Siamak F. Shahandashti
- **Copyright**: Copyright © 2023 Christopher Battarbee, Delaram Kahrobaei, Ludovic Perret, Siamak F. Shahandashti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.12900 (`arXiv:2304.12900`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Upstream Reuse

Root export module: [`Papers/arxiv_2304_12900.lean`](Papers/arxiv_2304_12900/) (all declarations live inside `namespace Papers.arxiv_2304_12900`).

| Module | Contents |
| :--- | :--- |
| [`SemidirectAction.lean`](Papers/arxiv_2304_12900/SemidirectAction.lean) | Semidirect product `G ⋊ Φ`, cycle map `s_{g, φ}`, periodicity, free transitive `ℤ_n`-action (`AddTorsor`), `n ∣ ord(g, φ)`, SDLP, and SCDH. |
| [`Identification.lean`](Papers/arxiv_2304_12900/Identification.lean) | Identification scheme `SPDH-ID`, completeness, special soundness (`N = 1` full, all `N` single-coordinate, `N ≥ 2` transcript-only counterexample), special HVZK, self-randomizing SDLP reduction, and `thm:id-security`. |
| [`Signature.lean`](Papers/arxiv_2304_12900/Signature.lean) | Two-relation Fiat–Shamir ROM security lemma, `SPDH-Sign`, correctness, sharp & repaired `thm:sig-sec`, total-query form, and zero-query counterexample. |
| [`QuantumPrimitives.lean`](Papers/arxiv_2304_12900/QuantumPrimitives.lean) | Abelian Hidden Shift (`HidesShift`), QFT unitary, phase qubits, oracle unitary, CNOT, Hadamard, and Y-basis measurements. |
| [`QuantumSieve.lean`](Papers/arxiv_2304_12900/QuantumSieve.lean) | Rejection-sampling Kuperberg sieve step, deterministic bucket pairing, and exact quantum-to-classical label-marginal commutation. |
| [`QuantumSieveAnalysis.lean`](Papers/arxiv_2304_12900/QuantumSieveAnalysis.lean) | Hoeffding concentration bounds on bucket survival and multi-stage sieve target-qubit guarantees. |
| [`CandidateGroup.lean`](Papers/arxiv_2304_12900/CandidateGroup.lean) | Candidate group `G_p` of order `p^3`, presentation, `|Aut(G_p)| = p^3 (p - 1)`, public refutations and sharp repair of `thm:compute-n`, and non-vacuity witnesses on `G_3` and `G_5`. |
| [`QuantumSDLP.lean`](Papers/arxiv_2304_12900/QuantumSDLP.lean) | Zero-`atan2` Kitaev angle reconstruction, odd/even Kuperberg hidden-shift solver (`2 ^ (22 * √(log n) + 34)`), SDLP-to-Hidden-Shift reduction (`thm:sdlp-comp`), and non-vacuity witness on `G_3`. |

**Upstream library reuse:**
- `Cslib` & `CslibFrontier`: `Cslib.Probability.PMF`, `CslibFrontier.Crypto.Game`, `CslibFrontier.Crypto.Protocols.SigmaProtocol.{Basic,Identification,FiatShamir,ForkingReduction}`, `CslibFrontier.Crypto.Protocols.Signature.RandomOracle`, `CslibFrontier.Foundations.Quantum.Measurement`, `CslibFrontier.Probability.{IID,Concentration,PMF}`.
- `Mathlib`: `SemidirectProduct`, `MulAut`, `AddTorsor`, `ZMod`, `Matrix`, `orderOf`, `commutatorElement`, `EuclideanSpace ℂ`, `LinearIsometryEquiv`, `PMF`, `MeasureTheory`, `Real.{cos,sin,log,sqrt,exp}`.

## 1:1 Source-to-Lean Map

All Lean identifiers below are rooted in `Papers.arxiv_2304_12900`.

| Paper Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| §1.1 Def: Semidirect product $G \ltimes \Phi$ (`main.tex:205-209`) | `SemidirectAutProd`, `FullSemidirect`, `SemidirectAutProd.mulEquivSemidirectProduct` | Faithful |
| §1.1 Prop: Group structure, size, inverse (`main.tex:212-219`) | `SemidirectAutProd.instGroup`, `SemidirectAutProd.card_eq_mul`, `SemidirectAutProd.inv_eq` | Faithful |
| §1.2 Def: Identification scheme (`main.tex:231-247`) | `IdentificationScheme` (`Cslib.Crypto.Protocols.SigmaProtocol`) | Faithful |
| §1.2 Def: Transcript & Completeness (`main.tex:300-302`) | `IdComplete` | Faithful |
| §1.2 Def: Direct attack game (`main.tex:306-313`) | `idDirectAttack` | Faithful |
| §1.2 Def: Eavesdropping attack (`main.tex:343-351`) | `idEavesdropAttack` | Faithful |
| §1.2 Def `def:knowledge`: Special soundness & HVZK (`main.tex:388-394`) | `IdSpecialSoundness`, `IdSpecialHVZK` | Faithful |
| §1.2 Def: Inversion attack game (`main.tex:398-405`) | `idInversionAttack` | Faithful |
| §1.3 Def: Signature scheme & CMA (`main.tex:413-421`) | `SignatureSchemeROM`, `chosenMessageAttackROM` | Faithful |
| §1.3 Def: Fiat–Shamir transform (`main.tex:455-474`) | `fiatShamirTransform` | Faithful |
| §2 Def: Cycle map $s_{g,\phi}$ (`main.tex:482-485`) | `sMap`, `mkFull_zpow` | Faithful |
| §2 Def: Cycle $\mathcal{X}_{g,\phi}$ (`main.tex:489-493`) | `cycleSet`, `CycleElem`, `cycleOf` | Faithful |
| §2 Thm `thm:addition-in-exps` (`main.tex:496-499`) | `sMap_add`, `sMap_add_comm` | Faithful |
| §2 Def `def:step`: Step action $\ast$ (`main.tex:512-515`) | `step`, `step_cycleOf`, `step_add` | Faithful |
| §2 Thm `cycle-structure` (`main.tex:526-529`) | `period`, `period_pos`, `sMap_period`, `sMap_eq_one_iff_dvd`, `sMap_eq_iff_modeq`, `card_cycleElem_eq_period`, `cycleSet_eq_image_fin` | Faithful |
| §2 Thm `thm:gp-action` (`main.tex:545-552`) | `zmodAction`, `vadd_eq_zmodAction`, `zmodAction_free`, `zmodAction_transitive`, `zmodAction_bijective_right` | Faithful |
| §2 Thm `thm:n-div` (`main.tex:571-573`) | `period_dvd_orderOf` | Faithful |
| §2.1 Def: SDLP (`main.tex:586-588`) | `sdlpGame`, `sdlpAdv` | Faithful |
| §3.1 Protocol `fig:spdh-id` (`SPDH-ID`, `main.tex:634-721`) | `SpdhSecret`, `SpdhPublic`, `spdhRelAll`, `spdhRelAny`, `spdhKeyGen`, `spdhSigma` | Faithful |
| §3.1 Thm `zkp-properties` (`main.tex:727-734`) | `spdhSigma_complete`, `spdhSigma_specialSoundness_one`, `spdhSigma_specialSoundness_any`, `not_transcriptOnly_full_specialSoundness`, `spdhSigma_specialHVZK` | Repaired (Note 2) |
| §3.1 Thm `thm:id-security` (`main.tex:752-755`) | `spdhIdToSdlp`, `spdhId_eavesdrop_security` | Generalizes (Note 4) |
| §3.2 Protocol `fig:spdh-sign` (`SPDH-Sign`, `main.tex:771-821`) | `spdhHashPoint`, `spdhSign`, `spdhSign_correct` | Faithful |
| §3.2 Thm `thm:sig-sec` (`main.tex:891-895`) | `spdhSignToSdlp`, `spdhSign_eufCma_security_sharp`, `spdhSign_eufCma_security`, `spdhSign_eufCma_security_of_totalQueries`, `spdhSign_zeroQuery_counterexample` | Repaired (Note 3) |
| §4.1 Def: Abelian Hidden Shift (`main.tex:916-918`) | `HidesShift` | Faithful |
| §4.1 Thm `thm:sdlp-comp` (`main.tex:921-923`) | `kuperbergSolver`, `kuperberg_hiddenShift`, `sdlp_hides_shift`, `sdlpQuantumSolver`, `sdlp_quantum_subexponential`, `nonVacuity_sdlp_quantum_candidateGroup_three` | Generalizes (Note 5) |
| §4.2 Def: SCDH (`main.tex:942-944`) | `scdhTarget`, `scdh_of_sdlp` | Faithful |
| §5 Def: Candidate group $G_p$ & structure (`main.tex:958-971`) | `CandidateGroup`, `CandidateGroup.toMatrix`, `CandidateGroup.card_candidateGroup`, `CandidateGroup.orderOf_genX`, `CandidateGroup.orderOf_genY`, `CandidateGroup.commutator_genX_genY`, `CandidateGroup.genX_pow_p_mem_center`, `CandidateGroup.candidateGroup_not_abelian`, `CandidateGroup.candidateGroup_generated_by_genX_genY`, `CandidateGroup.card_mulAut_candidateGroup` | Faithful |
| §5 Thm `thm:compute-n` (`main.tex:978-981`) | `CandidateGroup.claimedPeriodSet`, `CandidateGroup.exists_pair_period_eq_of_dvd_sub_one`, `CandidateGroup.thm_compute_n_false_of_prime_ge_five`, `CandidateGroup.thm_compute_n_false_of_odd_prime_identity`, `CandidateGroup.candidateGroup_period_dvd_and_le`, `CandidateGroup.candidateGroup_three_period_mem_claimedSet`, `CandidateGroup.nonVacuity_candidateGroup_three`, `CandidateGroup.nonVacuity_refutation_candidateGroup_five` | **Refuted & Repaired** (Note 1) |

## Refuted Key Results

- **Theorem `thm:compute-n` (`main.tex:978-984`, `arXiv:2304.12900`)** — disproved under standard Lean axioms by `Papers.arxiv_2304_12900.CandidateGroup.thm_compute_n_false_of_prime_ge_five` (for every prime $p \ge 5$, there exist $g \neq 1, \phi \neq 1$ with `period g φ = 2 ∉ claimedPeriodSet p`), `Papers.arxiv_2304_12900.CandidateGroup.exists_pair_period_eq_of_dvd_sub_one` (realizing every divisor $d \mid (p - 1)$ with $2 \le d$), and `Papers.arxiv_2304_12900.CandidateGroup.thm_compute_n_false_of_odd_prime_identity` (for every odd prime $p$, including $p = 3$, there exists $\phi \neq 1$ with `period 1 φ = 1 ∉ claimedPeriodSet p`), with non-vacuity witnesses `Papers.arxiv_2304_12900.CandidateGroup.nonVacuity_refutation_candidateGroup_five` ($G_5$) and `Papers.arxiv_2304_12900.CandidateGroup.nonVacuity_candidateGroup_three` ($G_3$). Sharp repair: `Papers.arxiv_2304_12900.CandidateGroup.candidateGroup_period_dvd_and_le` ($n \mid p^6(p - 1)$ and $1 \le n \le p^3 < p^6(p - 1)$ for all odd primes $p$) and `Papers.arxiv_2304_12900.CandidateGroup.candidateGroup_three_period_mem_claimedSet` ($p = 3, g \neq 1$).

Downstream results not formalized (depend on refuted `thm:compute-n`): None (no subsequent theorem in `main.tex` depends on `thm:compute-n`).

## Formalization Notes

1. **Divisor enumeration in Theorem `thm:compute-n` (`main.tex:978-984`, `arXiv:2304.12900`)**: The proof at `main.tex:983` correctly deduces $n \mid p^6 (p - 1)$ from Theorem `thm:n-div`, $|G_p| = p^3$, and $|\mathrm{Aut}(G_p)| = p^3 (p - 1)$, but treats $p - 1$ as though it had no proper divisors. Because $p - 1$ is even for every odd prime $p$, $p - 1$ is composite whenever $p \ge 5$, and every divisor $d \mid (p - 1)$ with $2 \le d$ is realized as `period g φ` for a non-trivial pair $(g, \phi)$ with $g \neq 1, \phi \neq 1$ (`Papers.arxiv_2304_12900.CandidateGroup.exists_pair_period_eq_of_dvd_sub_one`; in particular $d = 2$ yields `Papers.arxiv_2304_12900.CandidateGroup.thm_compute_n_false_of_prime_ge_five`, witnessed concretely on $G_5$ by `Papers.arxiv_2304_12900.CandidateGroup.nonVacuity_refutation_candidateGroup_five`). Likewise, $(1, \phi)$ with $\phi \neq 1$ is non-identity in $G_p \ltimes \mathrm{Aut}(G_p)$ yet has $n = 1$ (`Papers.arxiv_2304_12900.CandidateGroup.thm_compute_n_false_of_odd_prime_identity`). In addition, $n = |\mathcal{X}_{g,\phi}| \le |G_p| = p^3$ rules out all larger divisors in the claimed list. The sharp replacement `Papers.arxiv_2304_12900.CandidateGroup.candidateGroup_period_dvd_and_le` proves $n \mid p^6 (p - 1)$ and $1 \le n \le p^3 < p^6(p - 1)$ for all odd primes $p$, while `Papers.arxiv_2304_12900.CandidateGroup.candidateGroup_three_period_mem_claimedSet` shows the literal set holds at $p = 3$ for $g \neq 1$ (with joint non-vacuity witness `Papers.arxiv_2304_12900.CandidateGroup.nonVacuity_candidateGroup_three`).

2. **Special soundness for $N \ge 2$ and inversion-to-SDLP reduction in Theorem `zkp-properties` (2) and Theorem `thm:id-security` (`main.tex:727-766`, `arXiv:2304.12900`)**: For $N \ge 2$ and $n \ge 2$, two accepting transcripts $(I, c, p)$ and $(I, c', p')$ with $c \neq c'$ can agree on coordinate $1$ and differ only on coordinate $0$, so no transcript-only extractor can recover all $N$ secret coordinates of `spdhRelAll` (`not_transcriptOnly_full_specialSoundness`). Full special soundness holds at $N = 1$ (`spdhSigma_specialSoundness_one`), while for all $N \in \mathbb{N}$ the extractor `spdhExtractAny` satisfies exact special soundness for the single-coordinate relation `spdhRelAny` (`spdhSigma_specialSoundness_any`). Moreover, the proof sketch at `main.tex:764` proposes feeding $N$ identical copies of a single SDLP challenge to the inversion adversary, which would not match the independent uniform public key distribution of `spdhKeyGen`. Our reduction `sdlpOfOneWayAny` self-randomizes the SDLP challenge across all $N$ coordinates (`oneWayGame_spdhRelAny_le_sdlpGame`), producing the exact `spdhKeyGen` public-key marginal and proving the exact bound of `thm:id-security` (`spdhId_eavesdrop_security`).

3. **Verification random-oracle query term in Theorem `thm:sig-sec` (`main.tex:891-901`, `arXiv:2304.12900`)**: Under the standard ROM query-counting convention where $Q_{ro}$ counts the adversary's random-oracle queries (excluding the verifier's final hash evaluation), a zero-query adversary `zeroQueryForger` ($Q_s = Q_{ro} = 0$) still wins with probability $\ge 1 / 2^N$ (`zeroQueryForger_succProbability_ge`), which strictly exceeds $0/2^N + \sqrt{1 \cdot 1/n}$ whenever $4^N < n$ (`spdhSign_zeroQuery_counterexample`). The sharp Fiat–Shamir bound (`spdhSign_eufCma_security_sharp`) and its paper-form corollary (`spdhSign_eufCma_security`, for $N \ge 1$) carry $(Q_{ro} + 1) / 2^N$ (and sharpen $Q_s(Q_s + Q_{ro} + 1)/n$ to $Q_s(Q_s + Q_{ro})/n^N$). When $Q_{ro} \ge 1$ counts total queries including verification (so the adversary makes at most $Q_{ro} - 1$ hash queries), the literal $Q_{ro} / 2^N$ inequality holds verbatim (`spdhSign_eufCma_security_of_totalQueries`).

4. **Group hypothesis in Theorem `thm:id-security` and SCDH Definition (`main.tex:753, 943`, `arXiv:2304.12900`)**: The wording at `main.tex:753` and `main.tex:943` writes "finite abelian group" whereas the rest of the paper treats finite non-abelian groups. Both `spdhId_eavesdrop_security` and `scdhTarget` / `scdh_of_sdlp` are formalized for arbitrary finite groups $G$ (encompassing both abelian and non-abelian cases).

5. **Hidden-shift reduction display and modulus recovery in Theorem `thm:sdlp-comp` (`main.tex:921-935`, `arXiv:2304.12900`)**: Line `main.tex:932` prints an extra trailing $\circledast s_{g,\phi}(1)$ in the last line of the calculation, and since $s_{g,\phi}$ is periodic with period $n$, $x$ is determined modulo $n$. Theorem `sdlp_hides_shift` verifies the exact hidden-shift identity $f(z) = g(z + [x - 1]_n)$, and `sdlp_quantum_subexponential` proves unconditionally (via our complete formalization of Kuperberg's algorithm in `kuperberg_hiddenShift`) that `sdlpQuantumSolver` recovers $(x : \mathbb{Z}_n)$ with probability $\ge 2/3$ in at most $2^{22\sqrt{\ln n} + 34}$ coherent oracle queries and steps for any finite group $G$.
