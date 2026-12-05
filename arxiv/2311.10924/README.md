# Faster Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs

Complete Lean 4 (`v4.36.0`) formalization of Slobodan Mitrović and Theodore Pan,
*"Faster Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs"*
(`arXiv:2311.10924`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`, zero custom axioms, and concrete
non-degenerate joint-hypothesis witnesses for every headline result.

## Source & Attribution

- **Title**: *Faster Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs*
- **Author(s)**: Slobodan Mitrović, Theodore Pan
- **Copyright**: Copyright © 2023 Slobodan Mitrović, Theodore Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.10924 (`arXiv:2311.10924`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source-to-Lean Mapping

Every compiled algorithm, lemma, theorem, and headline result in
`main.tex` (`arXiv:2311.10924`) is formalized under
`namespace Papers.arxiv_2311_10924`:

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2311_10924.*`) | Module |
| :--- | :--- | :--- |
| Section 2 notation (`main.tex:229-250`) | `edgesBetween`, `outDegIn`, `inDegIn`, `density`, `maxDensity`, `IsDensestSubgraph`, `IsApproxDensest`, `threshold` | `Defs.lean` |
| Theorem 2.1 (`lemma:chernoff`, `main.tex:256-263`) | `chernoff_indep_two_sided`, `chernoff_indep_upper`, `chernoff_indep_lower` (recalling `CslibFrontier.Probability.Chernoff`) | `Probability.lean` |
| Algorithm 1 (`alg:peeling-iteration`, `main.tex:277-302`) | `peelSetS`, `peelSetT`, `vsetsUpdate`, `peelSeq`, `peeling_trace_approx`, `base_peeling_approx` | `Defs.lean` |
| Lemma 3.1 (`main.tex:304-311`) | `maxPeelSteps`, `peeling_passes_bound`, `maxPeelSteps_le_three_logb`, `maxPeelSteps_le_six_log_div` | `Defs.lean` |
| Algorithm 2 (`alg:first`, `main.tex:327-348`) | `algFirstPMF` | `MultiPass.lean` |
| Lemma 4.1 (`gtoh`, `main.tex:351-381`) | `lemma_gtoh` | `DigraphConcentration.lean` |
| Lemma 4.2 (`firstmem`, `main.tex:383-389`) | `lemma_firstmem`, `lemma_firstmem_uniform` | `MultiPass.lean` |
| Theorem 4.3 (`theorem:approx`, `main.tex:391-425`) | `theorem_approx_cubed`, `theorem_approx` | `MultiPass.lean` |
| Algorithm 3 (`alg:sample`, `main.tex:440-460`) | `setSampleStreamPMF`, `setSamplePMF`, `setSampleStreamPMF_eq_twoStage`, `setSamplePMF_negativelyCorrelated` | `SetSample.lean` |
| Algorithm 4 (`alg:random`, `main.tex:463-521`) | `SinglePassState`, `algRandomPMF`, `algRandomStreamPMF`, `algRandomOnlineAlg` (instantiating `CslibFrontier.Computability.Streaming.Basic`) | `SinglePassStream.lean` |
| Lemma 4.4 (`chernoff`, `main.tex:529-533`) | `NegativelyCorrelated`, `chernoff_negatively_correlated` (counterexample: `chernoff_one_sided_counterexample`) | `Probability.lean`, `Sampling.lean` |
| Lemma 4.5 (`newgtoh`, `main.tex:537-560`) | `lemma_newgtoh` (counterexample: `newgtoh_literal_p_counterexample`) | `SinglePassLemmas.lean` |
| Lemma 4.6 (`newhtog`, `main.tex:561-579`) | `lemma_newhtog`, `lemma_newhtog_ceil` | `SinglePassLemmas.lean` |
| Lemma 4.7 (`newmem`, `main.tex:580-608`) | `lemma_newmem`, `lemma_newmem_uniform` | `SinglePass.lean` |
| Theorem 4.8 (`theorem:semi-streaming`, `main.tex:610-622`) | `theorem_semi_streaming_unrescaled`, `theorem_semi_streaming`, `theorem_semi_streaming_stream` | `SinglePass.lean` |
| Lemma 4.9 (`theorem:capprox`, `main.tex:624-635`) | `cGrid`, `cGridCount`, `algRandomGridStreamPMF`, `lemma_capprox` | `SinglePassResult.lean` |
| Result 1 (`result:semi-streaming`, `main.tex:198-201`) | `bestGridState`, `result_semi_streaming` | `SinglePassResult.lean` |
| Theorem 5.1 (`theorem:MPC-superlinear`, `main.tex:669-726`) | `MPCRound`, `MPCPartition`, `mpcSuperlinearPMF`, `theorem_mpc_superlinear_unrescaled`, `theorem_mpc_superlinear` | `MPCModel.lean`, `MPC.lean` |
| Theorem 5.2 (`theorem:MPC-nearlylinear`, `main.tex:743-768`) | `mpcTwoSidedExactPeel`, `mpcNearlyLinearPMF`, `theorem_mpc_nearlylinear_unrescaled`, `theorem_mpc_nearlylinear` (counterexample: `mpc_swapped_peel_counterexample`) | `MPCModel.lean`, `MPC.lean` |
| Result 2 (`main.tex:203-209`) | `mpcGridPMF`, `bestMPCGridState`, `result_mpc_superlinear`, `result_mpc_nearlylinear`, `result_mpc` | `MPCResult.lean` |

## Formalization Notes

During formalization of `arXiv:2311.10924`, three local statements in the source text required
sharpening to make the formal proofs go through cleanly; in each case we include both a public
standard-Lean-axioms counterexample to the literal phrasing and the repaired statement used by
all downstream theorems:

1. **Two-sided negative correlation in Lemma 4.4 (`chernoff`, `main.tex:529-533`, `arXiv:2311.10924`)**:
   The statement of Lemma 4.4 in `main.tex:529-533` assumes only the upper-product inequality
   $\Pr[\bigwedge_{i \in S} X_i = 1] \le \prod_{i \in S} \Pr[X_i = 1]$ and concludes the two-sided
   Chernoff tail bound (including the lower tail $\Pr[X \le (1-\delta)\mu] \le e^{-\delta^2\mu/2}$).
   With only the upper-product condition, the lower tail can fail (for example, when $X_1 = X_2 = 0$
   with probability $1/2$ and $(1,0)$ or $(0,1)$ each with probability $1/4$). This is formalized by
   `Papers.arxiv_2311_10924.chernoff_one_sided_counterexample` (`Sampling.lean`). Following
   Panconesi and Srinivasan (1997), adding the matching lower-product condition
   $\Pr[\bigwedge_{i \in S} X_i = 0] \le \prod_{i \in S} \Pr[X_i = 0]$ (`NegativelyCorrelated`)
   yields the full two-sided Chernoff bound `Papers.arxiv_2311_10924.chernoff_negatively_correlated`
   (`Probability.lean`), and we prove that both `uniformSubsetPMF` (`Sampling.lean`) and
   `setSamplePMF` (`SetSample.lean`) satisfy this two-sided condition.

2. **Effective sampling probability in Lemma 4.5 (`newgtoh`, `main.tex:537-560`, `arXiv:2311.10924`)**:
   In Algorithm 3 (`alg:sample`, `main.tex:440-460`), edges in the remaining stream $E_{\mathrm{rem}}$
   are first selected into a prefix of size $n_{\mathrm{est}} \le |E_{\mathrm{rem}}|$ and then kept
   independently with probability $p$, so each edge in $E_{\mathrm{rem}}$ enters the sample with
   effective probability $q = (n_{\mathrm{est}} / |E_{\mathrm{rem}}|) p \le p$, whereas previously
   stored edges in $E'$ are kept with probability $p$. Consequently, the literal lower bound
   $p \cdot \deg_G(v) \le (1 + \varepsilon)\deg_H(v)$ stated in `main.tex:541-547` does not hold
   when $n_{\mathrm{est}} < |E_{\mathrm{rem}}|$ (even at $p = 1$, where edges outside the prefix are
   excluded with probability $1$). This is formalized by
   `Papers.arxiv_2311_10924.newgtoh_literal_p_counterexample` (`SinglePassLemmas.lean`). The
   repaired statement `Papers.arxiv_2311_10924.lemma_newgtoh` uses $q$ in the lower-tail degree
   bounds and $p$ in the upper-tail threshold, which matches the single-pass stream execution in
   Algorithm 4 (`SinglePassStream.lean`, `SinglePassCore.lean`, `SinglePass.lean`) once the
   exact-absorb threshold `tailThresh` and certified lower bound `s_est / √(|S||T|)` are used.

3. **Two-sided peeling direction in Theorem 5.2 (`theorem:MPC-nearlylinear`, `main.tex:752-753`, `arXiv:2311.10924`)**:
   The proof sketch of Theorem 5.2 (`main.tex:752-753`) writes: *"If $|S| / |T| \ge c$, we remove
   vertices from $T$ until $|S| / |T| < c$."* Because deleting vertices from $T$ decreases the
   denominator $|T|$ and therefore *increases* $|S| / |T|$, that loop cannot reduce $|S| / |T|$
   below $c$ while $T$ remains nonempty. This is formalized by
   `Papers.arxiv_2311_10924.mpc_swapped_peel_counterexample` (`MPCModel.lean`). Swapping the
   direction so that $S$ is peeled while $|S| \ge c|T|$ and $T$ is peeled while $|S| < c|T|$
   (`Papers.arxiv_2311_10924.mpcTwoSidedExactPeel` and `mpcTwoSidedExactPeel_spec` in
   `MPCModel.lean`) preserves the exact $(1 + \varepsilon)$ degree invariant while shrinking
   $|S| + |T|$ by a factor of $(1 + \varepsilon)$ per phase, recovering the full
   $O(\sqrt{\log_{1+\varepsilon} n})$-round guarantee of Theorem 5.2 (`theorem_mpc_nearlylinear`)
   and Result 2 (`result_mpc_nearlylinear`).

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2311_10924.lean` | Umbrella module re-exporting all 22 submodules |
| `Defs.lean` | Directed subgraph density, Algorithm 1 (`vsetsUpdate`), Lemma 3.1, master peeling approximation |
| `Probability.lean` | Theorem 2.1 (`CslibFrontier` Chernoff recall), Panconesi–Srinivasan MGF bounds, repaired Lemma 4.4 |
| `Sampling.lean` | `uniformSubsetPMF` & `bernoulliSubsetPMF` two-sided negative correlation, Lemma 4.4 counterexample |
| `SetSample.lean` | Algorithm 3 (`setSampleStreamPMF`, `setSamplePMF`), two-stage coupling, negative correlation |
| `DigraphConcentration.lean` | Degree and cardinality tails under negative correlation, Lemma 4.1 (`lemma_gtoh`) |
| `MultiPass.lean` | Algorithm 2 (`algFirstPMF`), Lemma 4.2 (`lemma_firstmem`), Theorem 4.3 (`theorem_approx`) |
| `SinglePassLemmas.lean` | Lemma 4.5 counterexample & repair (`lemma_newgtoh`), Lemma 4.6 (`lemma_newhtog`), `uniformStreamPMF` |
| `SinglePassStream.lean` | Algorithm 4 (`algRandomPMF`, `algRandomStreamPMF`, `algRandomOnlineAlg`) |
| `SinglePassCore.lean` | Single-pass trace invariants, step failure bounds, `singlePass_fail_le_div_pow6` |
| `SinglePass.lean` | Joint single-pass guarantee, Lemma 4.7 (`lemma_newmem`), Theorem 4.8 (`theorem_semi_streaming`) |
| `SinglePassResult.lean` | Geometric aspect-ratio grid `cGrid`, Lemma 4.9 (`lemma_capprox`), Result 1 (`result_semi_streaming`) |
| `MPCModel.lean` | Synchronous clique MPC model (`MPCRound`, `MPCPartition`), Theorem 5.2 counterexample & `mpcTwoSidedExactPeel` |
| `MPCStep.lean` | `ℝ≥0∞` supermartingale framework, MPC batch concentration, stream take/drop coupling |
| `MPCPhase.lean` | Distributed MPC phase machine (`mpcPhaseStepPMF`, `mpcRunPMF`, round & partition certificates) |
| `MPCCoupling.lean` | Coupled local-phase Markov chain (`mpcLocalStream_eq_coupled`) |
| `MPCTrace.lean` | Trace-augmented MPC invariants (`GoodMPCTrace`, `GoodMPCLocalTrace`, `goodMPCTrace_implies_bounds`) |
| `MPCLocalStep.lean` | Local-step memory bounds, pause/peel transitions, Branch-4 progress failure bound |
| `MPCLocalRun.lean` | Single local-step potential inequality and multi-step `mpc_local_run_potential_le` |
| `MPCAnalysis.lean` | Cross-phase supermartingale (`mpc_phase_step_potential_le`) and unified `mpc_joint_guarantee` |
| `MPC.lean` | Theorem 5.1 (`theorem_mpc_superlinear`) and Theorem 5.2 (`theorem_mpc_nearlylinear`) |
| `MPCResult.lean` | Parallel MPC aspect-ratio grid (`mpcGridPMF`, `bestMPCGridState`) and Result 2 (`result_mpc`) |
| `Witnesses.lean` | Asymmetric bipartite digraph family `asymBipartiteDigraph` and joint non-vacuity witnesses for all headline results |

## Implementation Notes

- **Approximation-factor rescaling and uniform constants**: Direct peeling on approximate degrees
  yields factor $2(1+\varepsilon)^3$ in multi-pass and $2(1+\varepsilon)^5 / (1-\varepsilon)^3$ in
  single-pass and MPC, with a $1/(1-\varepsilon)^2$ factor in local memory. Both the direct
  unrescaled theorems (`theorem_approx_cubed`, `theorem_semi_streaming_unrescaled`,
  `theorem_mpc_superlinear_unrescaled`, `theorem_mpc_nearlylinear_unrescaled`) and the exact
  $2(1+\varepsilon)$ / $(2+\varepsilon)$ statements (`theorem_approx`, `theorem_semi_streaming`,
  `result_semi_streaming`, `theorem_mpc_superlinear`, `theorem_mpc_nearlylinear`, `result_mpc`)
  are proved by standard $\varepsilon$-rescaling ($\varepsilon/4$, $\varepsilon/12$,
  $\varepsilon/36$), giving uniform $(1-\varepsilon)$-free memory bounds across all
  $\varepsilon \in (0, 1)$. In the super-linear MPC regime (`theorem_mpc_superlinear` and
  `result_mpc_superlinear`), the paper's asymptotic $n^{\delta} = \omega(\mathrm{poly}(\log n / \varepsilon))$
  regime is stated explicitly as a concrete dominance hypothesis `hdom` discharged on
  `Fin (2 ^ 200)` in `Witnesses.lean`.
- **Upstream reuse**: Builds directly on `Mathlib` (`Mathlib.Combinatorics.Digraph.Basic`),
  `Cslib` (`Cslib.Probability.PMF`), and `CslibFrontier`
  (`CslibFrontier.Computability.Streaming.Basic`,
  `CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds`,
  `CslibFrontier.Probability.Chernoff`, `CslibFrontier.Probability.PoissonBinomial`,
  `CslibFrontier.Probability.Product`, and
  `CslibFrontier.Probability.PMF.{Coin,Event,EventBind,ToReal,Uniform,Union}`).
