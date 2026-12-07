# Complex Homothetic Sections and Projections (`arXiv:2310.06206`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Complex homothetic sections and projections through a Helly type Theorem for cosets of $\mathbb{S}^1$*
- **Author(s)**: Jorge Luis Arocha, Javier Bracho, and Luis Montejano
- **Source**: https://arxiv.org/abs/2310.06206
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

Complete, `sorry`-free Lean 4 formalization (depending only on standard Lean axioms) of Jorge Luis
Arocha, Javier Bracho, and Luis Montejano, *Complex homothetic sections and projections through a
Helly type Theorem for cosets of $\mathbb{S}^1$* (`main.tex`, `arXiv:2310.06206v1`).

## Architecture

### Reusable Library (`PaperLib/`)
- `PaperLib/GroupTheory/Coset/Helly.lean` (re-exported via `PaperLib/GroupTheory/Coset.lean`):
  - Bézout 3-coset intersection lemma and finite Helly theorem for additive cosets of $\mathbb{Z}$
    (`AddSubgroup.zmultiples_inter_vadd_zmultiples_nonempty`,
    `AddSubgroup.inter_inter_nonempty_of_isAddCoset`,
    `AddSubgroup.sInter_nonempty_of_finite_isAddCoset`,
    `AddSubgroup.iInter_nonempty_of_finite_isAddCoset`), plus countable sharpness witness
    (`AddSubgroup.exists_countable_isAddCoset_pairwise_inter_iInter_empty`).
  - Classification of closed subgroups and closed cosets of `Circle` (`= ⊤` or finite cyclic),
    three-coset lemma, and arbitrary-family Helly theorem for closed cosets of `Circle`
    (`Circle.sInter_nonempty_of_isClosed_isMulCoset`,
    `Circle.iInter_nonempty_of_isClosed_isMulCoset`,
    `ClosedSubgroup.iInter_leftCoset_nonempty_circle`), plus non-closed three-coset sharpness
    witness (`Circle.exists_three_isMulCoset_pairwise_inter_inter_empty_circle`).
- Reuses `AddCircle.minimal_rotation_tfae` (`PaperLib.Topology.Instances.AddCircle`) and
  `AddCircle.homeomorphCircle` (`TauCeti.Topology.Circle.AddCircle`) for the irrational-rotation
  cone-rigidity proof in Theorem 3.

### Paper Modules (`Papers/arxiv_2310_06206/`)
- `Papers/arxiv_2310_06206/HomothetyGroup.lean`: Section 2 (`homothetySubgroup`,
  `closedHomothetySubgroup`, `homothetySet`, coset identity Eq. (3), subspace section and
  orthogonal projection monotonicity Eq. (1) / Eq. (2), line-intersection characterization Lemma 1),
  Section 3 bridges (`helly_series`, `helly_three_circle`, `helly_circle_cosets`,
  `helly_int_cosets`), plane/orthogonal decomposition helpers, and a non-degenerate
  `EuclideanSpace ℂ (Fin 3)` coset witness.
- `Papers/arxiv_2310_06206/Sections.lean`: Complex ellipsoids line counterexample (`2 ≤ n` and
  `3 ≤ n`), Note 1 Vandermonde-prime unbounded counterexample (`lemwlg_counterexample_unbounded`,
  `mainsec_counterexample_unbounded`), amended constant-modulus lemma `lemwlg` and plane-section
  theorems `mainsec`, `mainsec_compact`, and unbounded `Circle`-homothety `mainsec_circle`, plus
  the compact non-convex asymmetric 3D witness `witnessNonconvex_satisfies_mainsec`.
- `Papers/arxiv_2310_06206/Projections.lean`: Note 2 `n = 0` counterexample
  (`lemA_counterexample_dim_zero`), repaired Lemma 5 (and general Hilbert-space / closure versions
  `lemA_convex_general`, `lemA_convex_closure_on_submodule`, `lemA_finite_general`), unconditional
  Lemma 6 (`lemI`, `lemI_subgroup`, `lemI_set`, `lemI_closure_set`), cone-rigidity theorem
  `cone_invariant_of_isClosed_convex_exists_norm_gt_one`, full Theorem 3 (`mainproj`,
  `mainproj_convex`, `mainproj_finite`), and concrete witnesses `mainproj_convex_witness`
  (unbounded non-conical closed convex half-cylinder) and `mainproj_finite_witness` (asymmetric
  finite set).

## Source-to-Lean Map

| Paper result (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2310_06206.*`) | Status |
|:--- |:--- |:--- |
| Theorem 1 (l.113–119, 275–283) | `mainsec`, `mainsec_compact`, `mainsec_circle`; `mainsec_counterexample_unbounded` | Repaired (`Bornology.IsBounded K₁ ∨ Bornology.IsBounded K₂`) |
| Theorem 2 (l.125–127, 226–233) | `helly_circle_cosets`, `Circle.sInter_nonempty_of_isClosed_isMulCoset` | Faithful |
| Theorem 3 (l.134–140, 319–332) | `mainproj`, `mainproj_convex`, `mainproj_finite` | Faithful (proof repaired via closures & cone rigidity) |
| Section 2 Eq. (1) (l.153–155) | `homothetySubgroup_le_inter`, `homothetySet_subset_inter` | Generalizes |
| Section 2 Eq. (2) (l.156–162) | `smul_starProjection`, `homothetySubgroup_le_image_starProjection` | Generalizes |
| Section 2 Eq. (3) (l.164–171) | `leftCoset_homothetySubgroup_eq`, `isMulCoset_and_isClosed_homothetySet` | Faithful |
| Lemma 1 (l.175–181) | `homothetySubgroup_eq_iInter_lines`, `homothetySet_eq_iInter_lines` | Generalizes |
| Lemma 2 (l.187–201) | `helly_series`, `AddSubgroup.zmultiples_inter_vadd_zmultiples_nonempty` | Faithful |
| Lemma 3 (l.203–223) | `helly_three_circle`, `Circle.inter_inter_nonempty_of_isClosed_isMulCoset` | Generalizes (`IsClosed` needed only on `A, B`) |
| Theorem 4 (l.237–243) | `helly_int_cosets`, `AddSubgroup.sInter_nonempty_of_finite_isAddCoset` | Faithful |
| Ellipsoids Example (l.247–251) | `ellipsoids_line_counterexample`, `ellipsoids_line_counterexample_three` | Faithful |
| Lemma 4 (l.255–271) | `lemwlg`, `lemwlg_pos_or_degenerate`; `lemwlg_counterexample_unbounded` | Repaired (`Bornology.IsBounded K₁ ∨ Bornology.IsBounded K₂`) |
| Lemma 5 (l.287–296) | `lemA`, `lemA_closure`; `lemA_counterexample_dim_zero` | Repaired (`1 ≤ n` / `[Nontrivial E]`) |
| Lemma 6 (l.298–315) | `lemI`, `lemI_subgroup`, `lemI_set`, `lemI_closure_set` | Faithful (unconditional proof) |

## Formalization Notes

Verified mathematical notes and proof adjustments discovered during Lean 4 formalization of Jorge
Luis Arocha, Javier Bracho, and Luis Montejano, *Complex homothetic sections and projections
through a Helly type Theorem for cosets of $\mathbb{S}^1$* (`main.tex`).

### Note 1: Unbounded closed sets refute Lemma 4 and Theorem 1

1. **Source location**: `main.tex`, Theorem 1 (lines 113–119, proof lines 275–283) and Lemma 4
   (lines 255–271; specifically line 264 claiming *"for a nontrivial set $A \subset \mathbb{C}^n$,
   if $z_1 A = z_2 A$ then $|z_1| = |z_2|$"*). Both statements assume only that
   $K_1, K_2 \subset \mathbb{C}^n$ ($n \ge 3$) are closed, with no boundedness hypothesis.
2. **Mathematical counterexample**: Line 264 fails when $A$ is unbounded (for example
   $A = \mathbb{C}$ or $\{0\} \cup \{2^m : m \in \mathbb{Z}\}$, where $2 A = A$). In
   $\mathbb{C}^3$, take unit vectors $u_i$ ($i \in \mathbb{N}$) along the Vandermonde moment curve
   $(1, (i + 1)^{-1}, (i + 1)^{-2})$ and distinct odd primes $q_i = p_{2i+3} \ge 7$ with base
   exponents $b_i = \lfloor q_i / 2 \rfloor$ and shifts $a_0 = 0$, $a_i = 1$ ($i \ge 1$). Define
   $$K_1 := \{0\} \cup \bigcup_{i \in \mathbb{N}} \bigcup_{m \in \mathbb{Z}}
     \{2^{b_i + m q_i} u_i\}, \qquad
     K_2 := \{0\} \cup \bigcup_{i \in \mathbb{N}} \bigcup_{m \in \mathbb{Z}}
     \{2^{b_i + a_i + m q_i} u_i\}.$$
   Since $b_i \ge i + 2$ and $q_i - b_i \ge i + 2$, every closed ball avoiding $0$ intersects
   $K_1$ and $K_2$ in a finite set, so both sets are closed. Because any three vectors
   $u_{i_0}, u_{i_1}, u_{i_2}$ are linearly independent (nonvanishing Vandermonde determinant),
   every $2$-dimensional complex plane $\Lambda \subset \mathbb{C}^3$ contains at most two of the
   rays $u_i, u_j$. By the Chinese Remainder Theorem, there exists $k \in \mathbb{Z}$ satisfying
   $k \equiv a_i \pmod{q_i}$ and $k \equiv a_j \pmod{q_j}$, so $z_\Lambda := 2^k$ satisfies
   $z_\Lambda (\Lambda \cap K_1) = \Lambda \cap K_2$. However, a constant modulus $r$ across all
   planes would force $r = 2^{m_0 q_0} = 2^{1 + m_i q_i}$ for all $i \ge 1$, giving
   $q_i \mid (m_0 q_0 - 1)$ for all $i \ge 1$; this forces $m_0 q_0 = 1$, impossible since
   $q_0 \ge 7$. Hence no constant modulus $r$ exists across planes and no global $z \in \mathbb{C}$
   satisfies $z K_1 = K_2$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2310_06206.lemwlg_counterexample_unbounded`
   - `Papers.arxiv_2310_06206.mainsec_counterexample_unbounded`
   (defined in `Papers/arxiv_2310_06206/Sections.lean` using `erratumSectionsSet₁` and
   `erratumSectionsSet₂`, backed by `isClosed_erratumSectionsSet₁`,
   `isClosed_erratumSectionsSet₂`, `forall_plane_homothetic_erratumSections`,
   `not_exists_const_norm_erratumSections`, and `not_exists_global_homothety_erratumSections`).
4. **Sharp amended theorems**: Adding `Bornology.IsBounded K₁ ∨ Bornology.IsBounded K₂` yields
   the amended theorems `Papers.arxiv_2310_06206.lemwlg` and `Papers.arxiv_2310_06206.mainsec` (as
   well as the compact corollary `mainsec_compact`), while restricting the plane multipliers to
   `Circle` removes the boundedness requirement altogether in
   `Papers.arxiv_2310_06206.mainsec_circle` (all in `Papers/arxiv_2310_06206/Sections.lean`).

### Note 2: Dimension $n \ge 1$ omitted in Lemma 5

1. **Source location**: `main.tex`, Lemma 5 (lines 287–296), which states the reconstruction lemma
   for subsets $K_1, K_2 \subset \mathbb{C}^n$ without requiring $n \ge 1$.
2. **Mathematical counterexample**: In dimension $n = 0$, $\mathbb{C}^0 = \{0\}$ admits no
   $1$-dimensional complex subspaces $L$. Hence $K_1 = \emptyset$ and $K_2 = \{0\}$ are both
   closed real-convex and finite, satisfy $\pi_L(K_1) = \pi_L(K_2)$ vacuously for every complex
   line $L$, and yet $K_1 \neq K_2$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2310_06206.lemA_counterexample_dim_zero` in
     `Papers/arxiv_2310_06206/Projections.lean`.
4. **Sharp amended theorems**: Adding `1 ≤ n` (or `[Nontrivial E]` on arbitrary complex
   inner-product / Hilbert spaces) yields `Papers.arxiv_2310_06206.lemA` and `lemA_closure`,
   alongside general infinite-dimensional versions `lemA_convex_general`,
   `lemA_convex_closure_general`, `lemA_finite_general`, and `lemA_finite_closure_general` in
   `Papers/arxiv_2310_06206/Projections.lean`.

### Minor Source Proof Adjustments (Repaired Without Extra Statement Hypotheses)

- **Zero-multiplier branch in the proof of Lemma 4 (`main.tex` line 269)**: The paper splits a
  plane $\Lambda \not\supset L$ only according to whether $\Lambda \cap K_1$ is trivial, implicitly
  needing $\Lambda \cap K_2$ to be trivial whenever $\Lambda \cap K_1 \neq \{0\}$ would contradict
  $z_\Lambda = 0$. Proved cleanly in
  `Papers.arxiv_2310_06206.inter_subset_singleton_zero_iff_of_forall_plane` (`Sections.lean`) via
  $\mathrm{span}(x, y_0)$.
- **Empty homothety set in the proof of Lemma 6(2) (`main.tex` lines 310–314)**: The source proof
  assumes $H(K_1, K_2) \neq \emptyset$ to pick $z_0 \in H(K_1, K_2)$ and invoke Eq. (3). The
  conclusion of Lemma 6(2) holds unconditionally (including when $H(K_1, K_2) = \emptyset$) by
  applying Lemma 5 directly to $z K_1$ and $K_2$ (`lemI`, `lemI_set`, `lemI_set_general` in
  `Projections.lean`).
- **Non-closed projections and cone degeneracy in the proof of Theorem 3 (`main.tex` lines
  319–332)**: Orthogonal projections of unbounded closed convex sets onto planes need not be closed,
  and nontrivial closed convex cones can satisfy $z_1 A = z_2 A$ with $|z_1| \neq |z_2|$. The
  statement of Theorem 3 nevertheless holds without boundedness: `mainproj` (`Projections.lean`)
  repairs the proof by working with `closure (Δ.starProjection '' K)` and the cone-rigidity theorem
  `cone_invariant_of_isClosed_convex_exists_norm_gt_one`.
- **Exponential typo in Lemma 3 (`main.tex` line 217)**: $\varphi(n) = \exp(n \frac{2\pi}{m})$
  omits $i$; formalized with `ZMod.toCircle` in `PaperLib.GroupTheory.Coset.Helly`.
- **Unnecessary hypotheses in Lemma 1 (`main.tex` lines 175–178) and Lemma 3 (`main.tex` line
  203)**: `homothetySubgroup_eq_iInter_lines` holds for arbitrary subsets of any complex vector
  space (without closedness or $n \ge 3$), and `homothetySet_eq_iInter_lines` requires only
  `Nontrivial V` (`HomothetyGroup.lean`); similarly `helly_three_circle` /
  `Circle.inter_inter_nonempty_of_isClosed_isMulCoset` requires only two of the three cosets $A, B$
  to be closed, leaving $C$ an arbitrary coset (`PaperLib.GroupTheory.Coset.Helly`).
