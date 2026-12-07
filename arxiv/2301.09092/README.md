# `arxiv-2301.09092` — A Concept for Resemblance in Large Scale Geometry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> Shahab Kalantari, *A concept for resemblance in large scale geometry*, `arXiv:2301.09092v1` (`main.tex`).

## Formalization Notes

Source: Shahab Kalantari, *A concept for resemblance in large scale geometry*, `arXiv:2301.09092v1` (`main.tex`).

All statement discrepancies documented below occur in the compiled text of `arXiv:2301.09092v1` under the paper's standing assumptions; each is accompanied by a compiling counterexample on genuine mathematical carriers inside `namespace Papers.arxiv_2301_09092` together with the sharp amended theorem.

---

### 1. $R_0$ Separation of the Induced Nearness Topology Without Herrlich's Closure Axiom (§2.1, lines 62–70)

- **Compiled location**: `main.tex`, §2.1, Definition 2.1 (lines 62–69) and line 70.
- **Note**: Definition 2.1 defines a nearness $\mathfrak{N}$ on a nonempty set $X$ by four pretopological (merotopic) axioms (i)–(iv), deferring Herrlich's closure compatibility axiom ($\overline{\mathcal{A}} \in \mathfrak{N} \implies \mathcal{A} \in \mathfrak{N}$) to line 307 (*Herrlich nearness*). Line 70 states that defining $x \in \overline{A} \iff \{\{x\}, A\} \in \mathfrak{N}$ and calling $A$ closed when $\overline{A} = A$ yields an $R_0$ topology on $X$. Without Herrlich's closure compatibility axiom, the Čech preclosure operator `nearnessClosure` need not be idempotent, so topological closure in `nearnessTopology` is strictly larger than `nearnessClosure` and can fail $R_0$ symmetry.
- **Counterexample**: `exists_isNearness_not_r0Space_nearnessTopology` (`Preliminaries.lean`) constructs a four-axiom nearness $\mathfrak{N}$ on the nonempty type $\mathbb{N} \oplus \mathrm{Bool}$ whose induced topology fails `R0Space`.
- **Formalized statement**: `isCechClosureOp_nearnessClosure` and `nearnessTopology` construct the induced topology for any `IsNearness`, and `r0Space_nearnessTopology_of_isHerrlichNearness` (`Preliminaries.lean`) proves `R0Space` whenever `IsHerrlichNearness` holds.

---

### 2. Omitted Nonempty-Intersection Clause in the Printed Proximity Axioms (§2.1, lines 72–80)

- **Compiled location**: `main.tex`, §2.1, Definition 2.2 (lines 72–79) and line 80.
- **Note**: The four printed clauses (i)–(iv) of Definition 2.2 omit the standard Efremovič reflexivity clause $A \cap B \neq \emptyset \implies A \delta B$; without it, the empty binary relation satisfies (i)–(iv) on every nonempty set $X$ while giving $\overline{X} = \{x \in X \mid \{x\} \delta X\} = \emptyset \neq X$, so $\{A \subseteq X \mid \overline{A} = A\}$ does not contain $X$ and is not a topology.
- **Counterexample**: `emptyRel_satisfies_literal_proximity_axioms_and_closure_univ_eq_empty` (`Preliminaries.lean`) verifies on any nonempty type $X$ that `fun _ _ ↦ False` satisfies (i)–(iv) while `{x : X | rel {x} Set.univ} = ∅ ≠ Set.univ`.
- **Formalized statement**: Proximity spaces and clusters are formalized using the canonical `EfremovicProximity` structure (`PaperLib.Topology.Proximity.Efremovic`), which includes `rel_of_inter_nonempty`.

---

### 3. Openness of $X$ Inside Its Smirnov Compactification Requires Local Compactness (§2.1, line 87)

- **Compiled location**: `main.tex`, §2.1, line 87.
- **Note**: Line 87 states for a separated proximity space $(X, \delta)$ that the Smirnov compactification $(\mathfrak{X}, \delta^*)$ contains $X$ as an *open* dense subset. While `smirnovUnit δ` is always a dense topological embedding (Hausdorff compactification) when $X$ carries $\delta$'s induced topology, a dense subspace of a compact Hausdorff space is open if and only if it is locally compact.
- **Counterexample**: `not_isOpen_range_smirnovUnit_ratUnitInterval` (`SmirnovHigson.lean`) shows that on $\mathbb{Q} \cap [0, 1]$ (`TopologicalSpace.RatUnitInterval`) equipped with `EfremovicProximity.ofNormalSpace`, $(X, \delta)$ is a separated Efremovič proximity space inducing the ambient metric topology, yet `Set.range (smirnovUnit δ)` is not open in `SmirnovCompactification δ`.
- **Formalized statement**: `isOpen_range_smirnovUnit_iff_locallyCompactSpace` and `isOpen_range_smirnovUnit` (`SmirnovHigson.lean`) establish openness of `Set.range (smirnovUnit δ)` if and only if `LocallyCompactSpace X`.

---

### 4. Transposed Indices in the Printed AS.R Union Axiom (§2.2, line 120 & §3, line 177)

- **Compiled location**: `main.tex`, §2.2, Definition 2.8(i) (line 120) and §3, Example 3.6 (line 177).
- **Note**: Clause i) of Definition 2.8 is printed as "$A_i \lambda B_i$ for $i \in \{1, 2\}$ then $(A_1 \cup B_1) \lambda (A_2 \cup B_2)$" (and similarly on line 177 as "$A \lambda A'$ and $B \lambda B'$ implies $(A \cup A') \lambda (B \cup B')$"), transposing the summands relative to $(A_1 \cup A_2) \lambda (B_1 \cup B_2)$ in Kalantari–Honari (2016, Definition 1.1). For any reflexive relation $\lambda$, taking $A_1 = B_1 = S$ and $A_2 = B_2 = T$ in the printed formula forces $S \lambda T$ for all $S, T \subseteq X$.
- **Counterexample**: `literal_union_iff_universal_of_refl` and `not_literal_union_asrOfMetric_real` (`AsymptoticResemblance.lean`) prove that the literal formula forces universality on reflexive relations and fails for $(\mathbb{R}, \lambda_d)$.
- **Formalized statement**: `AsymptoticResemblance.union_rel` (`AsymptoticResemblance.lean`) states `Rel A₁ B₁ → Rel A₂ B₂ → Rel (A₁ ∪ A₂) (B₁ ∪ B₂)`.

---

### 5. Omission of the Empty Family in the Three-Point LS.R Example (§3, lines 154–158)

- **Compiled location**: `main.tex`, §3, Example 3.2 (lines 154–158).
- **Note**: For $X = \{a, b, c\}$, the displayed family $\mathfrak{C} = \{\{A\} \mid A \subseteq X\} \cup \{\{\{a\}, \{a, b\}\}, \{\{a, c\}, \{a, b, c\}\}\}$ omits the empty subset family $\emptyset \subseteq \mathcal{P}(X)$, which is required by downward closure $\emptyset \subseteq \{\{a\}\}$ (Definition 3.1(ii)).
- **Counterexample**: `empty_notMem_literal_finThreeCounterSet` (`LargeScaleResemblance.lean`) verifies `(∅ : Set (Set (Fin 3))) ∉ literalFinThreeCounterSet`.
- **Formalized statement**: `finThreeCounterLSR` (`LargeScaleResemblance.lean`) adjoins $\{\emptyset\}$ to `literalFinThreeCounterSet` and verifies all four LS.R axioms (as well as failure of LS-regularity in `not_isLSRegular_finThreeCounterLSR`, §6 Example 6.3).

---

### 6. Description of $\mathfrak{C}_{\mathcal{E}}$ on a Bounded Coarse Space (§3, line 182)

- **Compiled location**: `main.tex`, §3, Corollary 3.7(i) (line 182).
- **Note**: Line 182 asserts that if a coarse space $(X, \mathcal{E})$ is bounded, then $\mathfrak{C}_{\mathcal{E}} = \mathcal{P}(\mathcal{P}(X))$. For any $x \in X$ and any entourage $E \subseteq X \times X$, $E(\emptyset) = \emptyset$, so $\{x\} \subseteq E(\emptyset)$ fails and $\{\{x\}, \emptyset\} \notin \mathfrak{C}_{\mathcal{E}}$.
- **Counterexample**: `not_mem_coarseLSR_pair_singleton_empty` and `coarseLSR_Icc_ne_top` (`LargeScaleResemblance.lean`) show on the nonempty bounded connected metric coarse space $[0, 1]$ that `coarseLSR (Set.Icc (0 : ℝ) 1) ≠ ⊤` (while `isBounded_univ_Icc` holds).
- **Formalized statement**: `mem_coarseLSR_of_isSmall_univ_iff` and `mem_coarseLSR_of_isBounded_univ_iff` (`LargeScaleResemblance.lean`) prove that when $X$ is bounded, $\mathcal{A} \in \mathfrak{C}_{\mathcal{E}} \iff \emptyset \notin \mathcal{A} \vee \mathcal{A} \subseteq \{\emptyset\}$, while the equivalence $\tilde{\mathfrak{C}}_{\mathcal{E}} = \mathfrak{C}_{\mathcal{E}} \iff X\text{ is bounded}$ holds verbatim (`tildeCoarseLSR_eq_coarseLSR_iff_isBounded_univ`).

---

### 7. Properness and Empty-Member Conditions in $\mathfrak{C}_{\lambda_d} = \mathfrak{C}_{hX}$ (§4, lines 274–279)

- **Compiled location**: `main.tex`, §4, Proposition 4.3 (lines 274–279).
- **Note**: Proposition 4.3 states $\mathfrak{C}_{\lambda_d} = \mathfrak{C}_{hX}$ for an arbitrary metric space $(X, d)$, citing Proposition 4.22 and Corollary 4.24 of Kalantari–Honari (2016), where $(X, d)$ is a *proper* metric space and asymptotic resemblance is restricted to nonempty subsets:
  1. Without properness, on the connected metric space $X = (0, 1)$, the nonempty subsets $A_1 = (0, 1/3)$ and $A_2 = (2/3, 1)$ have finite Hausdorff distance ($\{A_1, A_2\} \in \mathfrak{C}_{\lambda_d}$), whereas the bounded Higson function $x \mapsto x$ separates their closures in $hX$ while $A_1$ accumulates on $\nu X$, giving $\{A_1, A_2\} \notin \mathfrak{C}_{hX}$.
  2. Even on proper $\mathbb{R}$, both $\{0\}$ and $\emptyset$ have empty trace on the Higson corona $\nu\mathbb{R}$, so $\{\{0\}, \emptyset\} \in \mathfrak{C}_{h\mathbb{R}}$, whereas $d_H(\{0\}, \emptyset) = \infty$ gives $\{\{0\}, \emptyset\} \notin \mathfrak{C}_{\lambda_d}$.
- **Counterexamples**: `not_metricHigsonLSR_eq_asrLSR_openUnitInterval` on `OpenUnitInterval` and `pair_singleton_empty_mem_metricHigsonLSR_and_notMem_asrLSR_real` on $\mathbb{R}$ (`TopologicalLSR.lean`).
- **Formalized statement**: Under `[ProperSpace X]`, `mem_metricHigsonLSR_iff_mem_asrLSR_of_empty_notMem` proves $\mathcal{A} \in \mathfrak{C}_{hX} \iff \mathcal{A} \in \mathfrak{C}_{\lambda_d}$ for every family $\mathcal{A}$ with $\emptyset \notin \mathcal{A}$, and `mem_metricHigsonLSR_iff` characterizes membership for all families $\mathcal{A} \subseteq \mathcal{P}(X)$.

---

### 8. Symmetry Requirement in the Locally Finite Coarse Structure on Discrete $\mathbb{R}$ (§4, lines 284–286)

- **Compiled location**: `main.tex`, §4, Example 4.5 (lines 284–286).
- **Note**: Example 4.5 defines $E \in \mathcal{E}$ on discrete $X = \mathbb{R}$ solely by requiring $E(x)$ to be finite for every $x \in X$. That one-sided condition is not closed under relational inversion $E \mapsto E^{-1}$ (Definition 2.4(ii)): for $E = \mathbb{R} \times \{0\}$ (under $E(A) = \{b \mid \exists a \in A, (a, b) \in E\}$), every slice $E(\{x\}) = \{0\}$ is finite whereas $E^{-1}(\{0\}) = \mathbb{R}$ is infinite.
- **Counterexample**: `asymLocallyFiniteNotInvClosed` (`TopologicalLSR.lean`) on `DiscreteReal`.
- **Formalized statement**: `locallyFiniteCoarseSpace` (`TopologicalLSR.lean`) requires both $E(\{x\})$ and $E^{-1}(\{x\})$ to be finite for each $x \in X$, establishing properness, compatibility, asymptotic normality, the homeomorphism `higsonLocallyFiniteHomeomorphOnePoint` ($h\mathbb{R}_{\mathrm{disc}} \cong \mathrm{OnePoint}\,\mathbb{R}_{\mathrm{disc}}$), and strict inclusions $\mathfrak{C}_{\mathcal{E}} < \tilde{\mathfrak{C}}_{\mathcal{E}} < \mathfrak{C}_{hX}$.

---

### 9. $R_0$ Separation, Higson Corona Intersections, and Non-Compactness for Induced Nearness (§4, lines 299–301, 317–319, 348–350)

- **Compiled locations**:
  - Theorem 4.8 (`main.tex`, §4, lines 299–301).
  - Proposition 4.11 (§4, lines 317–319).
  - Corollary 4.15 (§4, lines 348–350).
- **Discrepancies**:
  1. *Theorem 4.8*: While $\mathfrak{N}_{\mathfrak{C}_{\mathcal{E}}}$ is a nearness structure on every nonempty topological space $X$ with a connected coarse structure $\mathcal{E}$, its preclosure is $\{x \mid \overline{\{x\}} \cap \overline{A} \neq \emptyset\}$ (`nearnessClosure_inducedNearness_eq`), which induces the ambient topology of $X$ if and only if $X$ is $R_0$.
  2. *Proposition 4.11*: When $\mathcal{A} \in \mathfrak{N}_{\mathfrak{C}_{\mathcal{E}}}$ holds via the first disjunct $\bigcap_{A \in \mathcal{A}} \overline{A} \neq \emptyset$ of Definition 4.6, members of $\mathcal{A}$ can be bounded and therefore have empty trace on the Higson corona $\nu X$: for $X = \mathbb{R}$ and $\mathcal{A} = \{\{0\}\}$, $\mathcal{A} \in \mathfrak{N}_{\mathfrak{C}_d}$ yet $\nu\{0\} = \overline{\eta_{\mathbb{R}}(\{0\})} \cap \nu\mathbb{R} = \emptyset$.
  3. *Corollary 4.15*: For a compact metric space $(X, d)$ such as $X = [0, 1]$ with compactification $Y = [0, 1]$ ($\iota = \mathrm{id}$), no subset of $X$ is unbounded, so both $\mathfrak{N}_{\mathfrak{C}_d}$ and $\mathfrak{N}_Y$ equal $\{\mathcal{A} \mid \bigcap_{A \in \mathcal{A}} \overline{A} \neq \emptyset\}$.
- **Counterexamples**:
  1. `not_nearnessTopology_inducedNearness_coarseLSR_eq_sierpinskiBool` on `SierpinskiBool` (`InducedNearness.lean`).
  2. `singleton_zero_mem_inducedNearness_and_higsonCorona_eq_empty_real` on $\mathbb{R}$ (`InducedNearness.lean`).
  3. `inducedNearness_metricLSR_eq_topologicalNearness_unitInterval` on $[0, 1]$ (`InducedNearness.lean`).
- **Amended formulations** (`InducedNearness.lean`):
  1. `nearnessTopology_inducedNearness_coarseLSR_eq_iff_r0Space` and `nearnessTopology_inducedNearness_coarseLSR_eq` under `[R0Space X]`.
  2. `higson_closure_iInter_nonempty_of_mem_inducedNearness_coarseLSR` ($\bigcap_{A \in \mathcal{A}} \overline{\eta_X(A)} \neq \emptyset$ unconditionally in $hX$) and `higsonCorona_iInter_nonempty_of_mem_inducedNearness_coarseLSR` ($\bigcap_{A \in \mathcal{A}} \nu A \neq \emptyset$ whenever $\bigcap_{A \in \mathcal{A}} \overline{A} = \emptyset$).
  3. `inducedNearness_metricLSR_ne_topologicalNearness_of_not_compactSpace` and `inducedNearness_metricLSR_ne_topologicalNearness_iff_not_compactSpace` ($\mathfrak{N}_{\mathfrak{C}_d} \neq \mathfrak{N}_Y \iff \neg\mathrm{CompactSpace}\,X$ for nonempty metric spaces).

---

### 10. Empty-Set Edge Case in the Bounded-Degree Coarse Example on $\mathbb{N}$ (§6, line 447)

- **Compiled location**: `main.tex`, §6, Example 6.9 (line 447).
- **Note**: For the bounded-degree coarse structure $\mathcal{E}$ on $X = \mathbb{N}$ and $\mathfrak{C} = \mathfrak{C}_{\mathcal{E}}$, line 447 states that $A \lambda_{\mathfrak{C}} B$ holds if and only if $A$ and $B$ are both finite or both infinite. Because $\{0\}$ and $\emptyset$ are both finite while $\{\{0\}, \emptyset\} \notin \mathfrak{C}_{\mathcal{E}}$, $\neg (\{0\} \lambda_{\mathfrak{C}} \emptyset)$. The main claim of Example 6.9 (that `dyadicBlockFamily` is uniformly bounded in $(\mathbb{N}, \lambda_{\mathfrak{C}})$ but not in $(\mathbb{N}, \mathfrak{C}_{\mathcal{E}})$) is unaffected.
- **Counterexample**: `not_asrOfCoarse_boundedDegreeCoarseSpace_nat_rel_singleton_empty` (`RegularityAndCategory.lean`).
- **Formalized statement**: `asrOfCoarse_boundedDegreeCoarseSpace_nat_rel_iff_of_nonempty` (equivalence for nonempty subsets $A, B \subseteq \mathbb{N}$), `asrOfCoarse_boundedDegreeCoarseSpace_nat_rel_iff` (full characterization including $\emptyset$), `isASRUniformlyBounded_asrOfLSR_dyadicBlockFamily`, and `not_isLSRUniformlyBounded_coarseLSR_boundedDegreeCoarseSpace_dyadicBlockFamily` (`RegularityAndCategory.lean`).

---

### 11. Coarse Connectedness Requirement in the AS.R Proximity Construction (§2.2, lines 128–132)

- **Compiled location**: `main.tex`, §2.2, Definition 2.10 (lines 128–131) and line 132.
- **Note**: Definition 2.10 defines $A \delta B$ for a compatible proper coarse structure $\mathcal{E}$ on a normal topological space $X$ whose induced AS.R $(X, \lambda_{\mathcal{E}})$ is asymptotically normal, and line 132 states that $\delta$ is a separated proximity compatible with the topology of $X$ without assuming coarse connectedness (which is introduced later in §3 line 179 and assumed for LS.R spaces from §3 line 261 onward). Without `[CoarseSpace.IsConnected X]`, a subset can be unbounded solely because it meets two coarse components, so finite-union closure of bounded sets and asymptotic disjointness fail: on discrete `Fin 4` equipped with `finFourTwoCompCoarse` (separating $\{0, 1\}$ from $\{2, 3\}$), `T2Space`, `NormalSpace`, `CoarseSpace.IsProperCoarseSpace`, and `IsAsymptoticallyNormal (asrOfCoarse (Fin 4))` all hold, yet `asrProximityRel` holds for $A = \{0, 2\}$ and $B \cup C = \{1, 3\}$ while failing for $(A, B)$ ($B = \{1\}$) and $(A, C)$ ($C = \{3\}$).
- **Counterexample**: `finFourTwoCompCoarse` and `not_union_iff_asrProximityRel_finFourTwoCompCoarse` (`SmirnovHigson.lean`).
- **Formalized statement**: `asrProximity` (`SmirnovHigson.lean`) includes `[CoarseSpace.IsConnected X]`, yielding a separated topology-compatible `EfremovicProximity` (`isSeparatedProximity_asrProximity`, `toTopologicalSpace_asrProximity_eq`) and the Higson–Smirnov homeomorphism (`higsonHomeomorphSmirnov`).

---

### 12. Nonemptiness and Connectedness Scope in $\mathbf{A} \cong \mathbf{AS.R}$ (§6, lines 425–429 & 455–459)

- **Compiled location**: `main.tex`, §6, Definition 6.5 (lines 425–429) and Theorem 6.11 (lines 455–459, part i)).
- **Note**: Theorem 6.11(i) (lines 455–459) states that $\mathbf{A}$ (the full subcategory of $\mathbf{L}$ consisting of A-LS.R spaces) is isomorphic to "the category of all AS.R spaces and AS.R mappings." However, LS.R spaces in Definition 3.1 (line 147) have nonempty carriers, and §3 line 261 ("From now on we assume all LS.R spaces are connected") restricts $\mathbf{L}$, $\mathbf{R}$, and $\mathbf{A}$ to connected LS.R spaces, whereas §2.2, Definition 2.8 (line 118) defines AS.R spaces without nonemptiness or connectedness:
  1. `ULift Empty` carries an AS.R structure (`@asrOfCoarse (ULift Empty) ⊥`), while every object of `LSRCat` has a nonempty carrier.
  2. The two-point discrete AS.R space $(\mathrm{Fin}\,2, \lambda_{\bot})$ (`@asrOfCoarse (Fin 2) ⊥`) is disconnected (`¬ IsASRConnected`), so its induced `asrLSR` is not connected (`¬ IsLSRConnected`).
  3. Conversely, connectedness is necessary for Definition 6.5 (`asrOfLSR`) and in `LSRCat`/`ALSRCat`: on `Fin 2`, `finTwoOneParityLSR` is a disconnected LS-regular A-LS.R space whose pair relation $A \lambda B \iff \{A, B\} \in \mathfrak{C}$ fails `AsymptoticResemblance.exists_union_split` on $A_1 = \{0\}$, $A_2 = \{1\}$, and $B = \{1\}$.
- **Counterexamples**: `not_isASRConnected_discrete_finTwo`, `finTwoOneParityLSR`, `isALSRSpace_finTwoOneParityLSR`, `not_isLSRConnected_finTwoOneParityLSR`, and `not_exists_union_split_pair_mem_finTwoOneParityLSR` (`RegularityAndCategory.lean`).
- **Formalized statement**: `asrOfLSR` (`RegularityAndCategory.lean`) takes `(hconn : IsLSRConnected ℭ)` alongside `(hreg : IsLSRegular ℭ)` and yields a connected AS.R (`isASRConnected_asrOfLSR`); `LSRCat`, `LSRegularCat`, `ALSRCat`, and `ASRCat` bundle `[Nonempty carrier]` and connectedness (`IsLSRConnected` / `IsASRConnected`), yielding the strict isomorphism of categories `alsrToASRFunctor_comp_asrToALSRFunctor`, `asrToALSRFunctor_comp_alsrToASRFunctor`, and `alsrCatEquivASRCat`.

---

### Standing Conventions

- **Nonemptiness and connectedness**: Standing nonemptiness of carriers (§2.1 line 63; §3 line 147) and connectedness of LS.R / coarse / AS.R spaces from §3 line 261 onward ("From now on we assume all LS.R spaces are connected") are represented explicitly via `[Nonempty X]`, `IsLSRConnected`, `[CoarseSpace.IsConnected X]`, and `IsASRConnected` where used, and omitted where statements generalize without them.
- **Hausdorff normal spaces (`T4Space`)**: Following Roe (2003, Prop. 2.39; §2.2 line 112) and Naimpally–Warrack (1970), normal topological spaces admitting Hausdorff Higson/Smirnov compactifications carry `[T2Space X] [NormalSpace X]`. Separatedness of `asrProximity` in §2.2 Definition 2.10 requires `[T2Space X]`: on indiscrete `Bool` (`WithTopology Bool ⊤`, which is compact and normal but non-Hausdorff) equipped with the connected proper coarse structure `⊤`, `asrProximity` is well-defined yet fails `IsSeparatedProximity` (`not_isSeparatedProximity_asrProximity_indiscreteBool` in `SmirnovHigson.lean`).
- **Coarse boundedness on disconnected spaces**: In §3 Proposition 3.17 (lines 246–249), `isLSRMap_coarseLSR_of_isBornologous_of_preimage_isSmall` and `isLSRMap_tildeCoarseLSR_of_isBornologous_of_preimage_isSmall` prove the result unconditionally for arbitrary coarse spaces using Roe's Definition 2.15 boundedness `CoarseSpace.IsSmall` ($B \times B \in \mathcal{E}$), while `isLSRMap_coarseLSR_of_isCoarseMap` and `isLSRMap_tildeCoarseLSR_of_isCoarseMap` bridge to `CoarseSpace.IsCoarseMap` (defined via finite-covering boundedness `CoarseSpace.IsBounded`) on `[CoarseSpace.IsConnected X]`, where `IsSmall` and `IsBounded` coincide.

## Source & Attribution

- **Title**: *A concept for resemblance in large scale geometry*
- **Author(s)**: Shahab Kalantari
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2301.09092 (`arXiv:2301.09092v1`, `arXiv:2301.09092`); arXiv math.GT (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled mathematical definition, construction, example, question, lemma, proposition, theorem, and corollary in Sections 1–6 of `main.tex` (`arXiv:2301.09092v1`, lines 1–509). All declarations live inside `namespace Papers.arxiv_2301_09092` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, external theorem axioms, or unproved conjecture hypotheses. Cited background results from Roe (*Lectures on Coarse Geometry*, 2003), Naimpally–Warrack (*Proximity Spaces*, 1970), Kalantari–Honari (*Rocky Mountain J. Math.* 46, 2016), and Kalantari (*Arch. Math.* 110, 2018) are proved directly from canonical shared carriers (`CoarseSpace`, `CoarseSpace.IsProperCoarseSpace`, `CoarseSpace.HigsonCompactification`, `CoarseSpace.asymptoticDim`, `EfremovicProximity`, and `TopologicalSpace.IsHausdorffCompactification`).

Statement discrepancies in `arXiv:2301.09092v1` are documented with compiling counterexamples and sharp amended formulations in `## Formalization Notes`.

## Module Map

| Module | Sections (`main.tex`) | Summary |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2301_09092/Preliminaries.lean) | §2.1–2.2 (`lines 58–117`) | Subset-family join `familyJoin` and corefinement `Corefines`; pretopological and Herrlich nearness (`IsNearness`, `Nearness`, `nearnessTopology`, `IsHerrlichNearness`, $R_0$ separation and counterexample); proximity clusters (`IsProximityCluster`, `pointCluster`, `ultrafilterProximityCluster`); topological coarse structures (`topologicalCoarseSpace`) and the universal property of the Higson compactification (`existsUnique_continuous_higsonCompactification_lift`, Proposition 2.7). |
| [`AsymptoticResemblance.lean`](Papers/arxiv_2301_09092/AsymptoticResemblance.lean) | §2.2 (`lines 118–143`) | Asymptotic resemblance relations (`AsymptoticResemblance`), `asrOfCoarse` and `asrOfMetric`, asymptotic disjointness and normality (`isAsymptoticallyNormal_asrOfMetric`, `exists_unbounded_asymptoticallyDisjoint_subsets`), AS.R uniform boundedness (`IsASRUniformlyBounded`, Lemma 5.3), AS.R morphisms/equivalences and metric coarse equivalence characterizations, and cover-refinement asymptotic dimension (`asrAsymptoticDim`, `HasMetricCoverAsymptoticDimLE`). |
| [`SmirnovHigson.lean`](Papers/arxiv_2301_09092/SmirnovHigson.lean) | §2.1 (`line 87`) & §2.2 (`lines 128–132`) | Smirnov compactification (`SmirnovCompactification`, `smirnovEfremovicProximity`, `isHausdorffCompactification_smirnovUnit`, `isOpen_range_smirnovUnit_iff_locallyCompactSpace`); AS.R proximity `asrProximity` (Definition 2.10) and the homeomorphism `higsonHomeomorphSmirnov` between the Higson and Smirnov compactifications. |
| [`LargeScaleResemblance.lean`](Papers/arxiv_2301_09092/LargeScaleResemblance.lean) | §3 (`lines 144–261`) | Large scale resemblance structures (`IsLargeScaleResemblance`, `LargeScaleResemblance`), complete lattice structure, `finThreeCounterLSR` (Example 3.2), `coarseLSR` (Example 3.4), `metricLSR`, `tildeCoarseLSR`, `asrLSR`, `tildeAsrLSR` (Lemma 3.8), inclusion chains and bounded-space characterizations, boundedness and connectedness (Lemmas 3.12–3.13), and LS.R mappings and equivalences (Lemma 3.15, metric/coarse/AS.R comparisons). |
| [`TopologicalLSR.lean`](Papers/arxiv_2301_09092/TopologicalLSR.lean) | §4 (`lines 262–287`) | Topological LS.R `topologicalLSR`; Higson inclusions `coarseLSR_le_topologicalLSR_higsonUnit` and `tildeCoarseLSR_le_topologicalLSR_higsonUnit` (Proposition 4.2); proper metric characterization `mem_metricHigsonLSR_iff_mem_asrLSR_of_empty_notMem`; discrete $\mathbb{R}$ examples (Example 4.4, `locallyFiniteCoarseSpace`, `higsonLocallyFiniteHomeomorphOnePoint`). |
| [`InducedNearness.lean`](Papers/arxiv_2301_09092/InducedNearness.lean) | §4 (`lines 288–353`) | Induced nearness `inducedNearness` (Definition 4.6), entourage ball families `entourageBallFamily`, coarse induced nearness and $R_0$ topology theorem (`isNearness_inducedNearness_coarseLSR`, `nearnessTopology_inducedNearness_coarseLSR_eq_iff_r0Space`), Herrlich nearness corollary, Higson corona intersections (Proposition 4.11) and dyadic counterexample on $\mathbb{N}$, bunches (`IsBunch`), absence of bunches containing free metric near families (`not_subset_of_isBunch_inducedNearness_metricLSR`, Proposition 4.14, resolving Question 1.1 negatively), and non-compactness characterization for compactification nearness (`inducedNearness_metricLSR_ne_topologicalNearness_iff_not_compactSpace`). |
| [`AsymptoticDimension.lean`](Papers/arxiv_2301_09092/AsymptoticDimension.lean) | §5 (`lines 354–408`) | Transversal families `transversalFamily` and LS.R uniform boundedness `IsLSRUniformlyBounded` (Definition 5.1, Corollary 5.2), metric diameter characterization `isLSRUniformlyBounded_metricLSR_iff`, LS.R and coarse cover-refinement asymptotic dimension (`lsrAsymptoticDim`, `coarseCoverAsymptoticDim`, comparison with `CoarseSpace.asymptoticDim`), subspace monotonicity `lsrAsymptoticDim_subspaceLSR_le` (Proposition 5.7), invariance under large scale equivalence `lsrAsymptoticDim_eq_of_areLSREquivalent`, and `lsrAsymptoticDim_onePoint_nat` ($\mathrm{asdim}_{\mathfrak{C}_Y} \mathbb{N} = 1$). |
| [`RegularityAndCategory.lean`](Papers/arxiv_2301_09092/RegularityAndCategory.lean) | §6 (`lines 409–463`) | LS-regularity (`IsLSRegular`), canonical examples and counterexamples, induced asymptotic resemblance `asrOfLSR`, order and uniform-boundedness comparisons (Proposition 6.8 and `boundedDegreeCoarseSpace` counterexample on $\mathbb{N}$), A-LS.R spaces (`IsALSRSpace`), categories `LSRCat`, `LSRegularCat`, `ALSRCat`, and `ASRCat`, strict isomorphism `alsrToASRFunctor` / `asrToALSRFunctor` (`alsrCatEquivASRCat`), and reflectivity `instReflectiveAlsrToLSRegularFunctor`. |
