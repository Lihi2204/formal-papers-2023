module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louisa F. Barnsley, Michael F. Barnsley,
   "Blowups and Tops of Overlapping Iterated Function Systems", arXiv:2302.10372,
   https://arxiv.org/abs/2302.10372v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10372.Blowups
public import Papers.arxiv_2302_10372.FractalTops

/-!
# Top Blowups, Partial Tilings, and the Two-Dimensional Leaf IFS

This module formalizes under standard Lean axioms Sections 5.2 and 5.3 of Louisa F. Barnsley and
Michael F. Barnsley, *Blowups and Tops of Overlapping Iterated Function Systems*
(`arXiv:2302.10372v1`):

1. **Equal-ratio blowup level isometries**: for any equal-ratio similitude IFS on $\mathbb{R}^n$,
   the map $f_{-\mathbf{j}|_k} \circ f_{(\mathbf{i}|_k)^{\mathrm{rev}}}$ is a Euclidean isometry
   carrying $\mathcal{A}(\mathbf{i}|_k)$ onto $\mathcal{A}(\mathbf{j}|_k)$.
2. **Tiles and partial tilings**: `topTile` ($\mathrm{tile}(\mathbf{i}|_k . \mathbf{t}|_k) =
   f_{-\mathbf{i}|_k}(\pi_{\mathrm{top}}(\mathbf{t}|_k))$) with $\mathrm{tile}([], []) = A$ at
   depth $0$, and `topPartialTiling` ($\Pi_{\mathrm{top}}(\mathbf{i}|_k)$), establishing
   nonemptiness, pairwise disjointness, and union $\bigcup \Pi_{\mathrm{top}}(\mathbf{i}|_k) =
   \mathcal{A}_k$.
3. **Tile containment lemma**: if $i_k :: p \in \Sigma_{\mathrm{top},
   k+1}$ and $\mathrm{tile}(\mathbf{i}|_k . p) \subseteq \mathrm{tile}(\mathbf{i}|_{k+1} . j)$
   with $|j| = k + 1$, then $i_k :: p = j$.
4. **Partial tiling step structure, Example 3 counterexamples, and
   sharp repaired versions**: partition of $\Pi_{\mathrm{top}}(\mathbf{i}|_{k+1})$ into cancelling
   child tiles ($q_0 = i_k$) and non-cancelling tiles ($q_0 \ne i_k$); concrete counterexamples to
   the literal unique-child statement on `example3IFS` along $\overline{2}$ at $k = 1$ (where one
   parent contains two level-$2$ tiles) and $k = 3$ (where a parent has zero cancelling children);
   and sharp repaired theorems when $i_k :: p \in \Sigma_{\mathrm{top}, k+1}$ for all $p \in
   \Sigma_{\mathrm{top}, k}$, when $i_k = i_{\min}$, and under the Strong Open Set Condition.
5. **The $\overline{1}$ top tiling theorem**: nested monotonicity
   $\Pi_{\mathrm{top}}(\overline{1}|_k) \subseteq \Pi_{\mathrm{top}}(\overline{1}|_{k+1})$, exact
   non-cancelling shell decomposition, and pairwise-disjoint tiling
   $\Pi_{\mathrm{top}}(\overline{1}) = \bigcup_{k=1}^\infty \Pi_{\mathrm{top}}(\overline{1}|_k)$
   of $\mathcal{A}(\overline{1})$.
6. **Full-space blowups and the two-dimensional leaf IFS**: $\mathcal{A}(\mathbf{i}) =
   \mathbb{R}^n$ whenever $\mathrm{int}(A) \ne \emptyset$ (in particular for disjunctive
   $\mathbf{i}$), failure when $\mathrm{int}(A) = \emptyset$, and explicit construction and
   top-tiling instantiation of the two-dimensional overlapping leaf similitude IFS.

## Main declarations

- `Papers.arxiv_2302_10372.isometry_invWordMap_comp_wordMap_reverse_of_eq_ratio`,
  `Papers.arxiv_2302_10372.blowupLevel_isometry_image`
- `Papers.arxiv_2302_10372.topTile`, `Papers.arxiv_2302_10372.topPartialTiling`,
  `Papers.arxiv_2302_10372.pairwiseDisjoint_topPartialTiling`,
  `Papers.arxiv_2302_10372.sUnion_topPartialTiling`
- `Papers.arxiv_2302_10372.topTile_subset_succ_imp_eq`
- `Papers.arxiv_2302_10372.topPartialTiling_succ_eq_cancelling_union_noncancelling`,
  `Papers.arxiv_2302_10372.example3IFS_const_one_level1_parent_contains_two_tiles`,
  `Papers.arxiv_2302_10372.example3IFS_const_one_level3_parent_no_cancelling_child`,
  `Papers.arxiv_2302_10372.strichartz_topTiling_step_of_all_cons`,
  `Papers.arxiv_2302_10372.strichartz_topTiling_step_of_minTopIndex`,
  `Papers.arxiv_2302_10372.SatisfiesStrongOSC`,
  `Papers.arxiv_2302_10372.strichartz_topTiling_step_of_strongOSC`,
  `Papers.arxiv_2302_10372.satisfiesStrongOSC_cantorReflectionSimilitudeIFS`,
  `Papers.arxiv_2302_10372.cantorReflectionSimilitudeIFS_strongOSC_topTiling_step`
- `Papers.arxiv_2302_10372.onebarTopTiling`, `Papers.arxiv_2302_10372.onebar_topTiling_theorem`
- `Papers.arxiv_2302_10372.fractalBlowup_eq_univ_of_isDisjunctiveSeq_of_nonempty_interior`,
  `Papers.arxiv_2302_10372.cantorThirdsSimilitudeIFS_fractalBlowup_ne_univ`,
  `Papers.arxiv_2302_10372.leafSimilitudeIFS`,
  `Papers.arxiv_2302_10372.leafSimilitudeIFS_onebar_topTiling`

## Source correspondence

- `strichartz-barnsleyF1.tex` (`arXiv:2302.10372v1`):
  - Section 5.2 (`\label{topblowupsec}`, lines 632–887): blowup level isometries (lines 658–660),
    `topTile` and `topPartialTiling` (lines 670–702), Lemma 4 (`\label{containlemma}`, lines
    703–729), Theorem 6 (`\label{strichgentheorem}`, lines 800–841), Theorem 7
    (`\label{onebartheorem}`, lines 846–867), and full-space blowup $\mathcal{A}(\mathbf{i}) =
    \mathbb{R}^n$ (lines 881–882).
  - Section 5.3 (`\label{leafysec}`, lines 888–921): Equation `(\ref{leafifs})` (lines 902–914).

## Formalization notes

1. **Level index in $\Pi_{\mathrm{top}}(\mathbf{i}|k)$ (`arXiv:2302.10372v1`, Section 5.2,
   line 671)**: The first display equation writes $\pi_{\mathrm{top}}(\mathbf{t}|(k+1))$ inside
   $f_{-\mathbf{i}|k}$, whereas lines 681–701, Lemma 4, Theorem 6, and Theorem 7 use depth $k$
   ($\pi_{\mathrm{top}}(\mathbf{t}|k)$); we use depth $k$ throughout (`topPartialTiling`).
2. **Unique child per parent in Theorem 6 (`arXiv:2302.10372v1`, Section 5.2, lines 800–841)**:
   For `example3IFS` ($f_0(x) = 2x/3$, $f_1(x) = 2x/3 + 1/3$) along the reversible address
   $\overline{2} = \mathrm{const}\,1$, at $k = 1$ the
   parent tile $\mathrm{tile}([1] . [0]) = [-1/2, 1/2]$ contains two level-$2$ tiles
   $\mathrm{tile}([1, 1] . [1, 0]) = (1/4, 1/2]$ and $\mathrm{tile}([1, 1] . [0, 1]) = (-1/4, 1/4]$
   (the proof checked $P \subset T$ rather than $T \subset P$), and at $k = 3$ the parent tile
   $\mathrm{tile}([1, 1, 1] . [0, 0, 0])$ has zero cancelling children because $[1, 0, 0, 0] \notin
   \Sigma_{\mathrm{top}, 4}$.
3. **Nonempty interior for $\mathcal{A}(\mathbf{i}) = \mathbb{R}^n$ (`arXiv:2302.10372v1`,
   Section 5.2, lines 881–882)**: Disjunctivity of $\mathbf{i}$ yields $\mathcal{A}(\mathbf{i}) =
   \mathbb{R}^n$ when $\mathrm{int}(A) \ne \emptyset$ (e.g. when $A$ is homeomorphic to an
   $n$-ball), whereas when $\mathrm{int}(A) = \emptyset$ (such as the Cantor IFS
   `cantorThirdsSimilitudeIFS`) $\mathcal{A}(\mathbf{i}) \ne \mathbb{R}^n$ for every $\mathbf{i}$.
-/

@[expose] public section

namespace Papers.arxiv_2302_10372

open Set Filter TopologicalSpace Metric MeasureTheory Module
open scoped ENNReal NNReal Pointwise Topology

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)

/-! ### 1. Equal-Ratio Blowup Level Isometries -/

section EqualRatioBlowupIsometry

variable {ι : Type*} {n : ℕ}

private lemma wordProd_const_eq_pow (r : ℝ) (w : Dynamics.Word ι) :
    Dynamics.wordProd (fun _ : ι ↦ r) w = r ^ w.length := by
  induction w with
  | nil => simp
  | cons _ u ih => rw [Dynamics.wordProd_cons, ih, List.length_cons, pow_succ']

/-- For an equal-ratio similitude IFS ($r_j = r$ for all $j$) and equal-length words $|u| = |v|$,
the composite map $f_{-v} \circ f_{u^{\mathrm{rev}}}$ is a Euclidean isometry of $\mathbb{R}^n$. -/
theorem isometry_invWordMap_comp_wordMap_reverse_of_eq_ratio [Nonempty ι] (F : SimilitudeIFS ι n)
    {r : ℝ} (hr : ∀ j : ι, F.ratio j = r) {u v : Dynamics.Word ι} (hlen : u.length = v.length) :
    Isometry (invWordMap F.bijective_branch v ∘ Dynamics.wordMap F.branch u.reverse) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr_pos : 0 < r := hr i₀ ▸ F.ratio_pos i₀
  have hsim := F.isEuclideanSimilarityWith_invWordMap_comp_wordMap v u.reverse
  have hratio_eq : F.ratio = fun _ : ι ↦ r := funext hr
  have hdiv : Dynamics.wordProd F.ratio u.reverse / Dynamics.wordProd F.ratio v = 1 := by
    rw [hratio_eq, wordProd_const_eq_pow, wordProd_const_eq_pow, List.length_reverse, hlen,
      div_self (pow_ne_zero _ hr_pos.ne')]
  rw [hdiv] at hsim
  rw [isometry_iff_dist_eq]; intro x y
  simpa only [one_mul] using hsim.dist_eq x y

/-- For an equal-ratio similitude IFS,
$(f_{-\mathbf{j}|_k}) \circ (f_{(\mathbf{i}|_k)^{\mathrm{rev}}})$ is a Euclidean isometry mapping
$\mathcal{A}(\mathbf{i}|_k)$ onto $\mathcal{A}(\mathbf{j}|_k)$. -/
theorem blowupLevel_isometry_image [Finite ι] [Nonempty ι] (F : SimilitudeIFS ι n) {r : ℝ}
    (hr : ∀ j : ι, F.ratio j = r) (i j : ℕ → ι) (k : ℕ) :
    let g := invWordMap F.bijective_branch (Dynamics.seqRestrict j k) ∘
      Dynamics.wordMap F.branch (Dynamics.seqRestrict i k).reverse
    Isometry g ∧ g '' F.blowupLevel i k = F.blowupLevel j k := by
  refine ⟨isometry_invWordMap_comp_wordMap_reverse_of_eq_ratio F hr
    (by simp [Dynamics.length_seqRestrict]), ?_⟩
  rw [SimilitudeIFS.blowupLevel_def, SimilitudeIFS.blowupLevel_def, image_comp,
    ← image_comp (Dynamics.wordMap F.branch (Dynamics.seqRestrict i k).reverse)]
  have hid : Dynamics.wordMap F.branch (Dynamics.seqRestrict i k).reverse ∘
      invWordMap F.bijective_branch (Dynamics.seqRestrict i k) = id :=
    funext (wordMap_reverse_invWordMap F.bijective_branch _)
  rw [hid, image_id]

/-- For an equal-ratio similitude IFS, $\mathcal{A}(\mathbf{i}|_k)$ and $\mathcal{A}(\mathbf{j}|_k)$
are similar with scaling ratio $1$. -/
theorem areSimilarSetsWith_one_blowupLevel [Finite ι] [Nonempty ι] (F : SimilitudeIFS ι n) {r : ℝ}
    (hr : ∀ j : ι, F.ratio j = r) (i j : ℕ → ι) (k : ℕ) :
    AreSimilarSetsWith 1 (F.blowupLevel i k) (F.blowupLevel j k) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr_pos : 0 < r := hr i₀ ▸ F.ratio_pos i₀
  have hsim := F.isEuclideanSimilarityWith_invWordMap_comp_wordMap
    (Dynamics.seqRestrict j k) (Dynamics.seqRestrict i k).reverse
  have hratio_eq : F.ratio = fun _ : ι ↦ r := funext hr
  rw [hratio_eq, wordProd_const_eq_pow, wordProd_const_eq_pow, List.length_reverse,
    Dynamics.length_seqRestrict, Dynamics.length_seqRestrict,
    div_self (pow_ne_zero _ hr_pos.ne')] at hsim
  exact ⟨_, hsim, (blowupLevel_isometry_image F hr i j k).2⟩

end EqualRatioBlowupIsometry

/-! ### 2. Fractal-Top Tiles and Partial Tilings -/

section TopTilesAndPartialTilings

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
  [Finite ι] [LinearOrder ι] [Nonempty ι] {F : ι → X → X}

/-- The fractal-top tile $\mathrm{tile}(u . w) = f_{-u}(\pi_{\mathrm{top}}(w))$ for finite words
$u, w \in \iota^*$ and an invertible hyperbolic IFS $F$. -/
noncomputable def topTile (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (u w : Dynamics.Word ι) : Set X :=
  invWordMap hinv u '' piTopWord hw w

lemma topTile_def (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (u w : Dynamics.Word ι) :
    topTile hw hinv u w = invWordMap hinv u '' piTopWord hw w := rfl

/-- Depth-$0$ tile identity $\mathrm{tile}([], []) = A$. -/
@[simp] theorem topTile_nil_nil (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) :
    topTile hw hinv [] [] = (hw.attractor : Set X) := by
  simp [topTile_def, piTopWord_nil]

/-- $\mathrm{tile}(u . w)$ is nonempty if and only if $w \in \Sigma_{\mathrm{top}, |w|}$. -/
theorem nonempty_topTile_iff (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (u w : Dynamics.Word ι) :
    (topTile hw hinv u w).Nonempty ↔ w ∈ truncatedTopAddressSet hw w.length := by
  rw [topTile_def, image_nonempty, nonempty_piTopWord_iff]

/-- Every tile $\mathrm{tile}(u . w)$ is contained in $f_{-u}(A)$. -/
theorem topTile_subset_image_attractor (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (u w : Dynamics.Word ι) :
    topTile hw hinv u w ⊆ invWordMap hinv u '' (hw.attractor : Set X) :=
  image_mono (piTopWord_subset_attractor hw w)

/-- Distinct words $w_1 \ne w_2$ of equal length yield disjoint tiles $\mathrm{tile}(u . w_1)$ and
$\mathrm{tile}(u . w_2)$. -/
theorem disjoint_topTile_of_ne (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (u : Dynamics.Word ι)
    {w₁ w₂ : Dynamics.Word ι} (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    Disjoint (topTile hw hinv u w₁) (topTile hw hinv u w₂) :=
  disjoint_image_of_injective (bijective_invWordMap hinv u).1
    (disjoint_piTopWord_of_ne hw hlen hne)

/-- Cancelling child containment $\mathrm{tile}(\mathbf{i}|_{k+1} . i_k :: p) \subseteq
\mathrm{tile}(\mathbf{i}|_k . p)$. -/
theorem topTile_succ_cons_subset (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ℕ → ι) (k : ℕ) (p : Dynamics.Word ι) :
    topTile hw hinv (Dynamics.seqRestrict i (k + 1)) (i k :: p) ⊆
      topTile hw hinv (Dynamics.seqRestrict i k) p := by
  rw [topTile_def, topTile_def, Dynamics.seqRestrict_succ_append, invWordMap_append, image_comp,
    invWordMap_singleton]
  refine image_mono ?_
  calc invBranch hinv (i k) '' piTopWord hw (i k :: p)
      ⊆ invBranch hinv (i k) '' (F (i k) '' piTopWord hw p) :=
        image_mono (piTopWord_cons_subset_image hw (i k) p)
    _ = piTopWord hw p := image_invBranch_image_F hinv (i k) (piTopWord hw p)

/-- When $i_k = i_{\min}$ (paper's $1$), the cancelling child tile equals its parent tile:
$\mathrm{tile}(\mathbf{i}|_{k+1} . i_{\min} :: p) = \mathrm{tile}(\mathbf{i}|_k . p)$. -/
theorem topTile_succ_minTopIndex_cons (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) {i : ℕ → ι} {k : ℕ}
    (hik : i k = minTopIndex ι) (p : Dynamics.Word ι) :
    topTile hw hinv (Dynamics.seqRestrict i (k + 1)) (minTopIndex ι :: p) =
      topTile hw hinv (Dynamics.seqRestrict i k) p := by
  rw [topTile_def, topTile_def, Dynamics.seqRestrict_succ_append, hik, invWordMap_append,
    image_comp, invWordMap_singleton, image_invBranch_piTopWord_minTopIndex_cons]

/-- The level-$k$ top partial tiling $\Pi_{\mathrm{top}}(\mathbf{i}|_k) =
\{\mathrm{tile}(\mathbf{i}|_k . w) \mid w \in \Sigma_{\mathrm{top}, k}\}$. -/
noncomputable def topPartialTiling (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ℕ → ι) (k : ℕ) : Set (Set X) :=
  (fun w ↦ topTile hw hinv (Dynamics.seqRestrict i k) w) '' truncatedTopAddressSet hw k

lemma topPartialTiling_def (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ℕ → ι) (k : ℕ) :
    topPartialTiling hw hinv i k =
      (fun w ↦ topTile hw hinv (Dynamics.seqRestrict i k) w) '' truncatedTopAddressSet hw k := rfl

/-- At depth $0$, $\Pi_{\mathrm{top}}(\mathbf{i}|_0) = \{A\}$. -/
@[simp] theorem topPartialTiling_zero (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ℕ → ι) :
    topPartialTiling hw hinv i 0 = {(hw.attractor : Set X)} := by
  simp [topPartialTiling_def]

/-- Every tile in $\Pi_{\mathrm{top}}(\mathbf{i}|_k)$ is nonempty. -/
theorem nonempty_of_mem_topPartialTiling (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) {i : ℕ → ι} {k : ℕ} {T : Set X}
    (hT : T ∈ topPartialTiling hw hinv i k) : T.Nonempty := by
  rcases hT with ⟨w, hw_mem, rfl⟩
  rw [nonempty_topTile_iff, length_of_mem_truncatedTopAddressSet hw hw_mem]
  exact hw_mem

/-- Distinct tiles in $\Pi_{\mathrm{top}}(\mathbf{i}|_k)$ are pairwise disjoint. -/
theorem pairwiseDisjoint_topPartialTiling (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ℕ → ι) (k : ℕ) :
    (topPartialTiling hw hinv i k).PairwiseDisjoint id := by
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hne
  exact disjoint_topTile_of_ne hw hinv (Dynamics.seqRestrict i k)
    ((length_of_mem_truncatedTopAddressSet hw hw₁).trans
      (length_of_mem_truncatedTopAddressSet hw hw₂).symm)
    fun hw_eq ↦ hne (congr_arg _ hw_eq)

/-- The union of all tiles in $\Pi_{\mathrm{top}}(\mathbf{i}|_k)$ is $f_{-\mathbf{i}|_k}(A)$. -/
theorem sUnion_topPartialTiling (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ℕ → ι) (k : ℕ) :
    ⋃₀ topPartialTiling hw hinv i k =
      invWordMap hinv (Dynamics.seqRestrict i k) '' (hw.attractor : Set X) := by
  rw [topPartialTiling_def, sUnion_image]
  simp_rw [topTile_def]
  rw [← image_iUnion₂, biUnion_truncatedTopAddressSet_piTopWord]

/-- For a similitude IFS on $\mathbb{R}^n$, $\bigcup \Pi_{\mathrm{top}}(\mathbf{i}|_k) =
\mathcal{A}(\mathbf{i}|_k)$. -/
theorem sUnion_topPartialTiling_eq_blowupLevel {n : ℕ} (F : SimilitudeIFS ι n)
    (i : ℕ → ι) (k : ℕ) :
    ⋃₀ topPartialTiling F.isHyperbolicIFS_branch F.bijective_branch i k = F.blowupLevel i k :=
  sUnion_topPartialTiling F.isHyperbolicIFS_branch F.bijective_branch i k

/-- For any similitude IFS on $\mathbb{R}^n$, $\mathrm{tile}(u . w)$ is similar to
$\pi_{\mathrm{top}}(w)$ with scaling ratio $(\prod_{s \in u} r_s)^{-1}$. -/
theorem areSimilarSetsWith_topTile {n : ℕ} (F : SimilitudeIFS ι n) (u w : Dynamics.Word ι) :
    AreSimilarSetsWith (Dynamics.wordProd F.ratio u)⁻¹
      (piTopWord F.isHyperbolicIFS_branch w)
      (topTile F.isHyperbolicIFS_branch F.bijective_branch u w) :=
  ⟨invWordMap F.bijective_branch u, F.isEuclideanSimilarityWith_invWordMap u, rfl⟩

/-- For an equal-ratio similitude IFS on $\mathbb{R}^n$ and equal-length words $|u| = |v|$,
$\mathrm{tile}(u . w)$ and $\mathrm{tile}(v . w)$ are isometric (`AreSimilarSetsWith 1`). -/
theorem areSimilarSetsWith_one_topTile {n : ℕ} (F : SimilitudeIFS ι n) {r : ℝ}
    (hr : ∀ j : ι, F.ratio j = r) {u v : Dynamics.Word ι} (hlen : u.length = v.length)
    (w : Dynamics.Word ι) :
    AreSimilarSetsWith 1
      (topTile F.isHyperbolicIFS_branch F.bijective_branch u w)
      (topTile F.isHyperbolicIFS_branch F.bijective_branch v w) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr_pos : 0 < r := hr i₀ ▸ F.ratio_pos i₀
  have hsim := F.isEuclideanSimilarityWith_invWordMap_comp_wordMap v u.reverse
  have hratio_eq : F.ratio = fun _ : ι ↦ r := funext hr
  rw [hratio_eq, wordProd_const_eq_pow, wordProd_const_eq_pow, List.length_reverse, hlen,
    div_self (pow_ne_zero _ hr_pos.ne')] at hsim
  refine ⟨_, hsim, ?_⟩
  rw [topTile_def, topTile_def, image_comp, ← image_comp (Dynamics.wordMap F.branch u.reverse)]
  have hid : Dynamics.wordMap F.branch u.reverse ∘ invWordMap F.bijective_branch u = id :=
    funext (wordMap_reverse_invWordMap F.bijective_branch u)
  rw [hid, image_id]

/-! ### 3. Tile Containment Lemma -/

/-- **Tile containment lemma**: if $i_k :: p \in
\Sigma_{\mathrm{top}, k+1}$ and $\mathrm{tile}(\mathbf{i}|_k . p) \subseteq
\mathrm{tile}(\mathbf{i}|_{k+1} . j)$ with $|j| = k + 1$, then $i_k :: p = j$. -/
theorem topTile_subset_succ_imp_eq (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) {i : ℕ → ι} {k : ℕ}
    {p j : Dynamics.Word ι} (hp : i k :: p ∈ truncatedTopAddressSet hw (k + 1))
    (hj_len : j.length = k + 1)
    (hsub : topTile hw hinv (Dynamics.seqRestrict i k) p ⊆
      topTile hw hinv (Dynamics.seqRestrict i (k + 1)) j) :
    i k :: p = j := by
  have hsub' : piTopWord hw p ⊆ invBranch hinv (i k) '' piTopWord hw j := by
    have h1 := image_mono (f := Dynamics.wordMap F (Dynamics.seqRestrict i k).reverse) hsub
    rw [topTile_def, topTile_def, Dynamics.seqRestrict_succ_append, invWordMap_append,
      invWordMap_singleton, ← image_comp, ← image_comp] at h1
    have hid : Dynamics.wordMap F (Dynamics.seqRestrict i k).reverse ∘
        invWordMap hinv (Dynamics.seqRestrict i k) = id :=
      funext (wordMap_reverse_invWordMap hinv _)
    have hcomp : Dynamics.wordMap F (Dynamics.seqRestrict i k).reverse ∘
        (invWordMap hinv (Dynamics.seqRestrict i k) ∘ invBranch hinv (i k)) =
        invBranch hinv (i k) := by
      rw [← Function.comp_assoc, hid, Function.id_comp]
    rwa [hid, image_id, hcomp] at h1
  have hsub'' : piTopWord hw (i k :: p) ⊆ piTopWord hw j := by
    calc piTopWord hw (i k :: p)
        ⊆ F (i k) '' piTopWord hw p := piTopWord_cons_subset_image hw (i k) p
      _ ⊆ F (i k) '' (invBranch hinv (i k) '' piTopWord hw j) := image_mono hsub'
      _ = piTopWord hw j := image_F_image_invBranch hinv (i k) _
  have hne : (piTopWord hw (i k :: p)).Nonempty :=
    (nonempty_piTopWord_iff hw).mpr
      (by simpa only [length_of_mem_truncatedTopAddressSet hw hp] using hp)
  rcases hne with ⟨x, hx⟩
  by_contra hne_word
  exact Set.disjoint_left.mp
    (disjoint_piTopWord_of_ne hw ((length_of_mem_truncatedTopAddressSet hw hp).trans hj_len.symm)
      hne_word)
    hx (hsub'' hx)

/-- Corollary of `topTile_subset_succ_imp_eq`: if $i_k :: p \in \Sigma_{\mathrm{top}, k+1}$ and
$j = a :: q$ with $a \ne i_k$ and $|q| = k$, then $\mathrm{tile}(\mathbf{i}|_k . p)$ is not
contained in $\mathrm{tile}(\mathbf{i}|_{k+1} . j)$. -/
theorem not_topTile_subset_succ_of_head_ne (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) {i : ℕ → ι} {k : ℕ}
    {p q : Dynamics.Word ι} {a : ι} (hp : i k :: p ∈ truncatedTopAddressSet hw (k + 1))
    (hq_len : q.length = k) (ha : a ≠ i k) :
    ¬ (topTile hw hinv (Dynamics.seqRestrict i k) p ⊆
      topTile hw hinv (Dynamics.seqRestrict i (k + 1)) (a :: q)) := fun hsub ↦
  ha (List.cons.inj (topTile_subset_succ_imp_eq hw hinv hp (by simp [hq_len]) hsub)).1.symm

end TopTilesAndPartialTilings

/-! ### 4. Partial Tiling Step Structure, Counterexamples, and Sharp Repaired Theorems -/

section TopTilingStep

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
  [Finite ι] [LinearOrder ι] [Nonempty ι] {F : ι → X → X}

/-- Cancelling subcollection of $\Pi_{\mathrm{top}}(\mathbf{i}|_{k+1})$ consisting of child tiles
$\mathrm{tile}(\mathbf{i}|_{k+1} . i_k :: p)$. -/
noncomputable def cancellingTopTiles (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ℕ → ι) (k : ℕ) : Set (Set X) :=
  (fun w ↦ topTile hw hinv (Dynamics.seqRestrict i (k + 1)) w) ''
    {w ∈ truncatedTopAddressSet hw (k + 1) | w.head? = some (i k)}

/-- Non-cancelling subcollection of $\Pi_{\mathrm{top}}(\mathbf{i}|_{k+1})$ consisting of tiles
$\mathrm{tile}(\mathbf{i}|_{k+1} . a :: p)$ with $a \ne i_k$. -/
noncomputable def noncancellingTopTiles (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ℕ → ι) (k : ℕ) : Set (Set X) :=
  (fun w ↦ topTile hw hinv (Dynamics.seqRestrict i (k + 1)) w) ''
    {w ∈ truncatedTopAddressSet hw (k + 1) | w.head? ≠ some (i k)}

/-- Unconditional decomposition of $\Pi_{\mathrm{top}}(\mathbf{i}|_{k+1})$ into cancelling child
tiles and non-cancelling tiles:
1. $\Pi_{\mathrm{top}}(\mathbf{i}|_{k+1}) = \mathrm{cancellingTopTiles} \sqcup
   \mathrm{noncancellingTopTiles}$;
2. Every cancelling tile $\mathrm{tile}(\mathbf{i}|_{k+1} . i_k :: p)$ is nonempty and
   contained in its parent tile $\mathrm{tile}(\mathbf{i}|_k . p) \in
   \Pi_{\mathrm{top}}(\mathbf{i}|_k)$;
3. Every parent tile $P = \mathrm{tile}(\mathbf{i}|_k . p) \in \Pi_{\mathrm{top}}(\mathbf{i}|_k)$
   contains at most one cancelling tile in $\Pi_{\mathrm{top}}(\mathbf{i}|_{k+1})$, and contains one
   if and only if $i_k :: p \in \Sigma_{\mathrm{top}, k+1}$;
4. Every non-cancelling tile is nonempty and contains no parent tile $P =
   \mathrm{tile}(\mathbf{i}|_k . p)$ satisfying $i_k :: p \in \Sigma_{\mathrm{top}, k+1}$. -/
theorem topPartialTiling_succ_eq_cancelling_union_noncancelling
    (hw : Dynamics.IsHyperbolicIFS F) (hinv : ∀ i : ι, Function.Bijective (F i))
    (i : ℕ → ι) (k : ℕ) :
    topPartialTiling hw hinv i (k + 1) =
      cancellingTopTiles hw hinv i k ∪ noncancellingTopTiles hw hinv i k ∧
    Disjoint (cancellingTopTiles hw hinv i k) (noncancellingTopTiles hw hinv i k) ∧
    (∀ T ∈ cancellingTopTiles hw hinv i k,
      T.Nonempty ∧ ∃ P ∈ topPartialTiling hw hinv i k, T ⊆ P) ∧
    (∀ p ∈ truncatedTopAddressSet hw k,
      ({C ∈ cancellingTopTiles hw hinv i k |
        C ⊆ topTile hw hinv (Dynamics.seqRestrict i k) p}).Subsingleton ∧
      (({C ∈ cancellingTopTiles hw hinv i k |
        C ⊆ topTile hw hinv (Dynamics.seqRestrict i k) p}).Nonempty ↔
        i k :: p ∈ truncatedTopAddressSet hw (k + 1))) ∧
    (∀ T ∈ noncancellingTopTiles hw hinv i k,
      T.Nonempty ∧ ∀ p : Dynamics.Word ι,
        i k :: p ∈ truncatedTopAddressSet hw (k + 1) →
        ¬ (topTile hw hinv (Dynamics.seqRestrict i k) p ⊆ T)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [topPartialTiling_def, cancellingTopTiles, noncancellingTopTiles, ← image_union]
    congr 1; ext w; simp only [Set.mem_ofPred_eq, mem_union]; tauto
  · rw [Set.disjoint_left]
    rintro _ ⟨w₁, ⟨hw₁, hh₁⟩, rfl⟩ ⟨w₂, ⟨hw₂, hh₂⟩, heq⟩
    dsimp only at heq
    have hw_eq : w₁ = w₂ := by
      by_contra hne
      have hdisj := disjoint_topTile_of_ne hw hinv (Dynamics.seqRestrict i (k + 1))
        ((length_of_mem_truncatedTopAddressSet hw hw₁).trans
          (length_of_mem_truncatedTopAddressSet hw hw₂).symm) hne
      rw [heq, disjoint_self, Set.bot_eq_empty] at hdisj
      have hne₁ : (topTile hw hinv (Dynamics.seqRestrict i (k + 1)) w₁).Nonempty := by
        rw [nonempty_topTile_iff, length_of_mem_truncatedTopAddressSet hw hw₁]; exact hw₁
      exact hne₁.ne_empty hdisj
    exact hh₂ (hw_eq ▸ hh₁)
  · rintro _ ⟨w, ⟨hw_mem, hhead⟩, rfl⟩
    have hne : (topTile hw hinv (Dynamics.seqRestrict i (k + 1)) w).Nonempty := by
      rw [nonempty_topTile_iff, length_of_mem_truncatedTopAddressSet hw hw_mem]; exact hw_mem
    cases w with
    | nil => simp at hhead
    | cons a p =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      have hp_mem : p ∈ truncatedTopAddressSet hw k := by
        simpa using tail_mem_truncatedTopAddressSet hw hinv (Nat.le_add_left 1 k) hw_mem
      exact ⟨hne, topTile hw hinv (Dynamics.seqRestrict i k) p, ⟨p, hp_mem, rfl⟩,
        topTile_succ_cons_subset hw hinv i k p⟩
  · intro p hp_mem
    have hp_len := length_of_mem_truncatedTopAddressSet hw hp_mem
    have hsub_imp_eq : ∀ C ∈ cancellingTopTiles hw hinv i k,
        C ⊆ topTile hw hinv (Dynamics.seqRestrict i k) p →
        C = topTile hw hinv (Dynamics.seqRestrict i (k + 1)) (i k :: p) := by
      rintro _ ⟨w, ⟨hw_mem, hhead⟩, rfl⟩ hsub
      cases w with
      | nil => simp at hhead
      | cons a q =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        have hq_mem : q ∈ truncatedTopAddressSet hw k := by
          simpa using tail_mem_truncatedTopAddressSet hw hinv (Nat.le_add_left 1 k) hw_mem
        have hq_len := length_of_mem_truncatedTopAddressSet hw hq_mem
        have hne_c : (topTile hw hinv (Dynamics.seqRestrict i (k + 1)) (i k :: q)).Nonempty := by
          rw [nonempty_topTile_iff, length_of_mem_truncatedTopAddressSet hw hw_mem]; exact hw_mem
        rcases hne_c with ⟨x, hxc⟩
        have hx_p : x ∈ topTile hw hinv (Dynamics.seqRestrict i k) p := hsub hxc
        have hx_q : x ∈ topTile hw hinv (Dynamics.seqRestrict i k) q :=
          topTile_succ_cons_subset hw hinv i k q hxc
        have hqp : q = p := by
          by_contra hne_qp
          exact Set.disjoint_left.mp
            (disjoint_topTile_of_ne hw hinv (Dynamics.seqRestrict i k)
              (hq_len.trans hp_len.symm) hne_qp) hx_q hx_p
        rw [hqp]
    refine ⟨fun C₁ hC₁ C₂ hC₂ ↦ (hsub_imp_eq C₁ hC₁.1 hC₁.2).trans
      (hsub_imp_eq C₂ hC₂.1 hC₂.2).symm, ⟨?_, fun hcons ↦ ?_⟩⟩
    · rintro ⟨C, hC_canc, hC_sub⟩
      rw [hsub_imp_eq C hC_canc hC_sub] at hC_canc
      rcases hC_canc with ⟨w, ⟨hw_mem, _⟩, heq⟩
      have hne_c : (topTile hw hinv (Dynamics.seqRestrict i (k + 1)) (i k :: p)).Nonempty := by
        rw [← heq, nonempty_topTile_iff, length_of_mem_truncatedTopAddressSet hw hw_mem]
        exact hw_mem
      rw [nonempty_topTile_iff, List.length_cons, hp_len] at hne_c
      exact hne_c
    · exact ⟨topTile hw hinv (Dynamics.seqRestrict i (k + 1)) (i k :: p),
        ⟨⟨i k :: p, ⟨hcons, rfl⟩, rfl⟩, topTile_succ_cons_subset hw hinv i k p⟩⟩
  · rintro _ ⟨w, ⟨hw_mem, hhead⟩, rfl⟩
    have hne : (topTile hw hinv (Dynamics.seqRestrict i (k + 1)) w).Nonempty := by
      rw [nonempty_topTile_iff, length_of_mem_truncatedTopAddressSet hw hw_mem]; exact hw_mem
    exact ⟨hne, fun p hp_cons hsub ↦ hhead <| by
      rw [← topTile_subset_succ_imp_eq hw hinv hp_cons
        (length_of_mem_truncatedTopAddressSet hw hw_mem) hsub]; rfl⟩

/-- When $\mathbf{i}$ is reversible, the cancelling subcollection of
$\Pi_{\mathrm{top}}(\mathbf{i}|_{k+1})$ is always nonempty (witnessed by $p =
(\mathbf{i}|_k)^{\mathrm{rev}}$). -/
theorem exists_cancelling_child_of_isReversibleTopSeq
    (hw : Dynamics.IsHyperbolicIFS F) (hinv : ∀ i : ι, Function.Bijective (F i))
    {i : ℕ → ι} (hi : IsReversibleTopSeq hw i) (k : ℕ) :
    (cancellingTopTiles hw hinv i k).Nonempty :=
  ⟨topTile hw hinv (Dynamics.seqRestrict i (k + 1)) (i k :: (Dynamics.seqRestrict i k).reverse),
    ⟨i k :: (Dynamics.seqRestrict i k).reverse,
      ⟨hi.cons_reverse_seqRestrict_mem k, rfl⟩, rfl⟩⟩

/-! #### Counterexamples on `example3IFS` Along Reversible $\overline{2}$ (`k = 1` and `k = 3`) -/

private lemma topTile_example3IFS_level1_zero :
    topTile isHyperbolicIFS_example3IFS bijective_example3IFS [1] [0] =
      Icc (-1 / 2 : ℝ) (1 / 2) := by
  rw [topTile_def, invWordMap_singleton, piTopWord_singleton, topPartitionPiece_example3IFS_zero]
  ext x; simp only [mem_image, invBranch_example3IFS_one, mem_Icc]
  exact ⟨fun ⟨y, ⟨hy0, hy1⟩, hyx⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨(2 * x + 1) / 3, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma topTile_example3IFS_level2_one_zero :
    topTile isHyperbolicIFS_example3IFS bijective_example3IFS [1, 1] [1, 0] =
      Ioc (1 / 4 : ℝ) (1 / 2) := by
  rw [topTile_def, invWordMap_cons, invWordMap_singleton,
    piTopWord_example3IFS_pairs.2.2.1]
  ext x; simp only [mem_image, Function.comp_apply, invBranch_example3IFS_one, mem_Ioc]
  exact ⟨fun ⟨y, ⟨hy0, hy1⟩, hyx⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨(4 * x + 5) / 9, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma topTile_example3IFS_level2_zero_one :
    topTile isHyperbolicIFS_example3IFS bijective_example3IFS [1, 1] [0, 1] =
      Ioc (-1 / 4 : ℝ) (1 / 4) := by
  rw [topTile_def, invWordMap_cons, invWordMap_singleton,
    piTopWord_example3IFS_pairs.2.1]
  ext x; simp only [mem_image, Function.comp_apply, invBranch_example3IFS_one, mem_Ioc]
  exact ⟨fun ⟨y, ⟨hy0, hy1⟩, hyx⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨(4 * x + 5) / 9, ⟨by linarith, by linarith⟩, by ring⟩⟩

/-- **Counterexample 1 to literal Theorem 6**: for `example3IFS`
($f_0(x) = 2x/3$, $f_1(x) = 2x/3 + 1/3$) and the reversible top address $\overline{2} =
\mathrm{const}\,1$, at $k = 1$ the parent tile $\mathrm{tile}([1] . [0]) = [-1/2, 1/2] \in
\Pi_{\mathrm{top}}(\overline{2}|_1)$ contains **two distinct** nonempty tiles of
$\Pi_{\mathrm{top}}(\overline{2}|_2)$, namely the cancelling child $\mathrm{tile}([1, 1] . [1, 0])
= (1/4, 1/2]$ and the non-cancelling tile $\mathrm{tile}([1, 1] . [0, 1]) = (-1/4, 1/4]$. -/
theorem example3IFS_const_one_level1_parent_contains_two_tiles :
    let i : ℕ → Fin 2 := fun _ ↦ 1
    let P := topTile isHyperbolicIFS_example3IFS bijective_example3IFS [1] [0]
    let C₁ := topTile isHyperbolicIFS_example3IFS bijective_example3IFS [1, 1] [1, 0]
    let C₂ := topTile isHyperbolicIFS_example3IFS bijective_example3IFS [1, 1] [0, 1]
    IsReversibleTopSeq isHyperbolicIFS_example3IFS i ∧
    P ∈ topPartialTiling isHyperbolicIFS_example3IFS bijective_example3IFS i 1 ∧
    C₁ ∈ topPartialTiling isHyperbolicIFS_example3IFS bijective_example3IFS i 2 ∧
    C₂ ∈ topPartialTiling isHyperbolicIFS_example3IFS bijective_example3IFS i 2 ∧
    C₁ ≠ C₂ ∧ C₁ ⊆ P ∧ C₂ ⊆ P := by
  dsimp only
  have h0_mem : [(0 : Fin 2)] ∈ truncatedTopAddressSet isHyperbolicIFS_example3IFS 1 := by
    change [(0 : Fin 2)] ∈ truncatedTopAddressSet isHyperbolicIFS_example3IFS [(0 : Fin 2)].length
    rw [← nonempty_piTopWord_iff, piTopWord_singleton, topPartitionPiece_example3IFS_zero]
    exact nonempty_Icc.mpr (by norm_num)
  have h10_mem : [(1 : Fin 2), 0] ∈ truncatedTopAddressSet isHyperbolicIFS_example3IFS 2 := by
    change [(1 : Fin 2), 0] ∈
      truncatedTopAddressSet isHyperbolicIFS_example3IFS [(1 : Fin 2), 0].length
    rw [← nonempty_piTopWord_iff, piTopWord_example3IFS_pairs.2.2.1]
    exact nonempty_Ioc.mpr (by norm_num)
  have h01_mem : [(0 : Fin 2), 1] ∈ truncatedTopAddressSet isHyperbolicIFS_example3IFS 2 := by
    change [(0 : Fin 2), 1] ∈
      truncatedTopAddressSet isHyperbolicIFS_example3IFS [(0 : Fin 2), 1].length
    rw [← nonempty_piTopWord_iff, piTopWord_example3IFS_pairs.2.1]
    exact nonempty_Ioc.mpr (by norm_num)
  refine ⟨isReversibleTopSeq_example3IFS_const_one, ⟨[0], h0_mem, rfl⟩, ⟨[1, 0], h10_mem, rfl⟩,
    ⟨[0, 1], h01_mem, rfl⟩, ?_, ?_, ?_⟩
  · intro heq
    have hmem : (1 / 2 : ℝ) ∈
        topTile isHyperbolicIFS_example3IFS bijective_example3IFS [1, 1] [1, 0] := by
      rw [topTile_example3IFS_level2_one_zero]; norm_num
    rw [heq, topTile_example3IFS_level2_zero_one] at hmem; norm_num at hmem
  · rw [topTile_example3IFS_level2_one_zero, topTile_example3IFS_level1_zero]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)
  · rw [topTile_example3IFS_level2_zero_one, topTile_example3IFS_level1_zero]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))

/-- **Counterexample 2 to literal Theorem 6**: for `example3IFS`
and $\overline{2} = \mathrm{const}\,1$, at $k = 3$ the parent tile
$\mathrm{tile}([1, 1, 1] . [0, 0, 0]) \in \Pi_{\mathrm{top}}(\overline{2}|_3)$ is nonempty, yet
$[1, 0, 0, 0] \notin \Sigma_{\mathrm{top}, 4}$, so it has **zero** cancelling children in
$\Pi_{\mathrm{top}}(\overline{2}|_4)$. -/
theorem example3IFS_const_one_level3_parent_no_cancelling_child :
    let i : ℕ → Fin 2 := fun _ ↦ 1
    let p : Dynamics.Word (Fin 2) := [0, 0, 0]
    let P := topTile isHyperbolicIFS_example3IFS bijective_example3IFS (Dynamics.seqRestrict i 3) p
    IsReversibleTopSeq isHyperbolicIFS_example3IFS i ∧
    P ∈ topPartialTiling isHyperbolicIFS_example3IFS bijective_example3IFS i 3 ∧
    P.Nonempty ∧
    i 3 :: p ∉ truncatedTopAddressSet isHyperbolicIFS_example3IFS 4 ∧
    {C ∈ cancellingTopTiles isHyperbolicIFS_example3IFS bijective_example3IFS i 3 | C ⊆ P} = ∅ := by
  dsimp only
  have hp_mem : [(0 : Fin 2), 0, 0] ∈ truncatedTopAddressSet isHyperbolicIFS_example3IFS 3 := by
    have h0 : (fun _ : ℕ ↦ (0 : Fin 2)) ∈ topAddressSet isHyperbolicIFS_example3IFS :=
      isReversibleTopSeq_example3IFS_const_zero.mem_topAddressSet
    simpa [seqRestrict_constMinTopSeq] using
      seqRestrict_mem_truncatedTopAddressSet isHyperbolicIFS_example3IFS h0 3
  have h1000_not : [(1 : Fin 2), 0, 0, 0] ∉ truncatedTopAddressSet isHyperbolicIFS_example3IFS 4 :=
    fun hmem ↦ not_mem_truncatedTopAddressSet_example3IFS_one_zero_zero
      (dropLast_mem_truncatedTopAddressSet isHyperbolicIFS_example3IFS (by norm_num : 1 ≤ 4) hmem)
  refine ⟨isReversibleTopSeq_example3IFS_const_one, ⟨[0, 0, 0], hp_mem, rfl⟩, ?_, h1000_not, ?_⟩
  · rw [nonempty_topTile_iff]; exact hp_mem
  · ext C; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hC_canc, hC_sub⟩
    exact h1000_not
      (((topPartialTiling_succ_eq_cancelling_union_noncancelling isHyperbolicIFS_example3IFS
        bijective_example3IFS (fun _ ↦ 1) 3).2.2.2.1 [0, 0, 0] hp_mem).2.mp ⟨C, hC_canc, hC_sub⟩)

/-! #### Sharp Repaired Versions of Theorem 6 -/

/-- **Sharp repaired Theorem 6 (general prepending hypothesis)**: when $i_k :: p \in
\Sigma_{\mathrm{top}, k+1}$ for every $p \in \Sigma_{\mathrm{top}, k}$, every parent tile
$P \in \Pi_{\mathrm{top}}(\mathbf{i}|_k)$ contains a unique cancelling child in
$\Pi_{\mathrm{top}}(\mathbf{i}|_{k+1})$ and is not contained in any non-cancelling tile. -/
theorem strichartz_topTiling_step_of_all_cons
    (hw : Dynamics.IsHyperbolicIFS F) (hinv : ∀ i : ι, Function.Bijective (F i))
    {i : ℕ → ι} {k : ℕ}
    (hall : ∀ p ∈ truncatedTopAddressSet hw k, i k :: p ∈ truncatedTopAddressSet hw (k + 1)) :
    (∀ P ∈ topPartialTiling hw hinv i k,
      ∃! C ∈ cancellingTopTiles hw hinv i k, C ⊆ P) ∧
    (∀ T ∈ noncancellingTopTiles hw hinv i k,
      ∀ P ∈ topPartialTiling hw hinv i k, ¬ (P ⊆ T)) := by
  have hstep := topPartialTiling_succ_eq_cancelling_union_noncancelling hw hinv i k
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp_mem, rfl⟩
    obtain ⟨hsub, hne_iff⟩ := hstep.2.2.2.1 p hp_mem
    obtain ⟨C, hC_canc, hC_sub⟩ := hne_iff.mpr (hall p hp_mem)
    exact ⟨C, ⟨hC_canc, hC_sub⟩, fun C' ⟨hC'_canc, hC'_sub⟩ ↦
      hsub ⟨hC'_canc, hC'_sub⟩ ⟨hC_canc, hC_sub⟩⟩
  · rintro T hT _ ⟨p, hp_mem, rfl⟩
    exact (hstep.2.2.2.2 T hT).2 p (hall p hp_mem)

/-- **Sharp repaired Theorem 6 at $i_k = i_{\min}$ (paper's $1$)**: every parent tile
$P \in \Pi_{\mathrm{top}}(\mathbf{i}|_k)$ equals its unique cancelling child in
$\Pi_{\mathrm{top}}(\mathbf{i}|_{k+1})$. -/
theorem strichartz_topTiling_step_of_minTopIndex
    (hw : Dynamics.IsHyperbolicIFS F) (hinv : ∀ i : ι, Function.Bijective (F i))
    {i : ℕ → ι} {k : ℕ} (hik : i k = minTopIndex ι) :
    ∀ P ∈ topPartialTiling hw hinv i k, P ∈ cancellingTopTiles hw hinv i k := by
  rintro _ ⟨p, hp_mem, rfl⟩
  refine ⟨minTopIndex ι :: p, ⟨?_, by simp [hik]⟩, topTile_succ_minTopIndex_cons hw hinv hik p⟩
  exact (minTopIndex_cons_mem_truncatedTopAddressSet_iff hw (hinv (minTopIndex ι)).1).mpr hp_mem

/-- Strong Open Set Condition: there exists an open set $O \subseteq X$ intersecting the attractor
$A$ such that $\bigcup_{i \in \iota} F_i(O) \subseteq O$ and $F_i(O) \cap F_j(O) = \emptyset$
for $i \ne j$. -/
def SatisfiesStrongOSC (hw : Dynamics.IsHyperbolicIFS F) : Prop :=
  ∃ O : Set X, IsOpen O ∧ (O ∩ (hw.attractor : Set X)).Nonempty ∧
    (∀ i : ι, F i '' O ⊆ O) ∧ Pairwise (fun i j ↦ Disjoint (F i '' O) (F j '' O))

/-- Under the Strong Open Set Condition (`SatisfiesStrongOSC hw`) and open bijective branches,
every finite word is a truncated top address: $\Sigma_{\mathrm{top}, m} = \iota^m$. -/
theorem truncatedTopAddressSet_eq_wordsOfLength_of_satisfiesStrongOSC
    (hw : Dynamics.IsHyperbolicIFS F) (hinv : ∀ i : ι, Function.Bijective (F i))
    (hopen : ∀ i : ι, IsOpenMap (F i)) (hosc : SatisfiesStrongOSC hw) (m : ℕ) :
    truncatedTopAddressSet hw m = Dynamics.wordsOfLength ι m := by
  have hword_open : ∀ u : Dynamics.Word ι, IsOpenMap (Dynamics.wordMap F u) := by
    intro u; induction u with
    | nil => rw [Dynamics.wordMap_nil]; exact IsOpenMap.id
    | cons a v ih => rw [Dynamics.wordMap_cons]; exact (hopen a).comp ih
  have hword_cont : ∀ u : Dynamics.Word ι, Continuous (Dynamics.wordMap F u) := by
    intro u; induction u with
    | nil => rw [Dynamics.wordMap_nil]; exact continuous_id
    | cons a v ih => rw [Dynamics.wordMap_cons]; exact (hw.continuous a).comp ih
  refine Subset.antisymm (truncatedTopAddressSet_subset_wordsOfLength hw m) fun w hw_len ↦ ?_
  rw [Dynamics.mem_wordsOfLength_iff] at hw_len
  rw [← hw_len, ← nonempty_piTopWord_iff hw]
  rcases hosc with ⟨O, hO_open, ⟨x₀, hx₀O, hx₀A⟩, hO_maps, hO_disj⟩
  have hA_cl : (hw.attractor : Set X) ⊆ closure O :=
    attractor_subset_closure_of_image_subset hw ⟨x₀, hx₀O⟩ hO_maps
  refine ⟨Dynamics.wordMap F w x₀, (mem_piTopWord_iff hw).mpr
    ⟨⟨x₀, hx₀A, rfl⟩, fun c hc_len hlt ⟨y, hyA, hxy⟩ ↦ ?_⟩⟩
  have hne_cw : c ≠ w := fun heq ↦ topWordLt_irrefl w (heq ▸ hlt)
  have hdisj_cw := disjoint_wordMap_image_of_length_eq hO_maps hO_disj (fun i ↦ (hinv i).1)
    hc_len hne_cw
  have hmem_w : Dynamics.wordMap F w x₀ ∈ Dynamics.wordMap F w '' O := ⟨x₀, hx₀O, rfl⟩
  have hmem_c : Dynamics.wordMap F w x₀ ∈ closure (Dynamics.wordMap F c '' O) := by
    rw [← hxy]
    exact image_closure_subset_closure_image (hword_cont c) ⟨y, hA_cl hyA, rfl⟩
  exact Set.disjoint_left.mp
    (hdisj_cw.closure_left (hword_open w O hO_open)) hmem_c hmem_w

/-- **Sharp repaired Theorem 6 under the Strong Open Set Condition**: when $F$ satisfies
`SatisfiesStrongOSC hw` with open bijective branches, for **every** $\mathbf{i} \in
\Sigma_{\mathrm{top}}$ and $k \in \mathbb{N}$:
1. Every tile in $\Pi_{\mathrm{top}}(\mathbf{i}|_k)$ contains a unique cancelling child in
   $\Pi_{\mathrm{top}}(\mathbf{i}|_{k+1})$;
2. No non-cancelling tile in $\Pi_{\mathrm{top}}(\mathbf{i}|_{k+1})$ is contained in any tile of
   $\Pi_{\mathrm{top}}(\mathbf{i}|_k)$;
3. Every tile in $\Pi_{\mathrm{top}}(\mathbf{i}|_k)$ contains **literally a unique** tile of
   $\Pi_{\mathrm{top}}(\mathbf{i}|_{k+1})$. -/
theorem strichartz_topTiling_step_of_strongOSC
    (hw : Dynamics.IsHyperbolicIFS F) (hinv : ∀ i : ι, Function.Bijective (F i))
    (hopen : ∀ i : ι, IsOpenMap (F i)) (hosc : SatisfiesStrongOSC hw)
    (i : ℕ → ι) (k : ℕ) :
    (∀ P ∈ topPartialTiling hw hinv i k,
      ∃! C ∈ cancellingTopTiles hw hinv i k, C ⊆ P) ∧
    (∀ T ∈ noncancellingTopTiles hw hinv i k,
      ∀ P ∈ topPartialTiling hw hinv i k, ¬ (T ⊆ P)) ∧
    (∀ P ∈ topPartialTiling hw hinv i k,
      ∃! C ∈ topPartialTiling hw hinv i (k + 1), C ⊆ P) := by
  have hall : ∀ p ∈ truncatedTopAddressSet hw k,
      i k :: p ∈ truncatedTopAddressSet hw (k + 1) := by
    intro p hp_mem
    rw [truncatedTopAddressSet_eq_wordsOfLength_of_satisfiesStrongOSC hw hinv hopen hosc]
      at hp_mem ⊢
    simp only [Dynamics.mem_wordsOfLength_iff, List.length_cons, Nat.add_right_cancel_iff]
      at hp_mem ⊢
    exact hp_mem
  have h1 := (strichartz_topTiling_step_of_all_cons hw hinv hall).1
  have hword_open : ∀ u : Dynamics.Word ι, IsOpenMap (Dynamics.wordMap F u) := by
    intro u; induction u with
    | nil => rw [Dynamics.wordMap_nil]; exact IsOpenMap.id
    | cons a v ih => rw [Dynamics.wordMap_cons]; exact (hopen a).comp ih
  have hword_cont : ∀ u : Dynamics.Word ι, Continuous (Dynamics.wordMap F u) := by
    intro u; induction u with
    | nil => rw [Dynamics.wordMap_nil]; exact continuous_id
    | cons a v ih => rw [Dynamics.wordMap_cons]; exact (hw.continuous a).comp ih
  rcases hosc with ⟨O, hO_open, ⟨x₀, hx₀O, hx₀A⟩, hO_maps, hO_disj⟩
  have hA_cl : (hw.attractor : Set X) ⊆ closure O :=
    attractor_subset_closure_of_image_subset hw ⟨x₀, hx₀O⟩ hO_maps
  have h2 : ∀ T ∈ noncancellingTopTiles hw hinv i k,
      ∀ P ∈ topPartialTiling hw hinv i k, ¬ (T ⊆ P) := by
    rintro _ ⟨w, ⟨hw_mem, hhead⟩, rfl⟩ _ ⟨p, _, rfl⟩ hsub
    cases w with
    | nil =>
      have hlen := length_of_mem_truncatedTopAddressSet hw hw_mem
      simp at hlen
    | cons a q =>
      simp only [List.head?_cons] at hhead
      have hmem_pi : Dynamics.wordMap F (a :: q) x₀ ∈ piTopWord hw (a :: q) := by
        refine (mem_piTopWord_iff hw).mpr
          ⟨⟨x₀, hx₀A, rfl⟩, fun c hc_len hlt ⟨y, hyA, hxy⟩ ↦ ?_⟩
        have hne_cw : c ≠ a :: q := fun heq ↦ topWordLt_irrefl _ (heq ▸ hlt)
        have hdisj_cw := disjoint_wordMap_image_of_length_eq
          hO_maps hO_disj (fun j ↦ (hinv j).1) hc_len hne_cw
        have hmem_c : Dynamics.wordMap F (a :: q) x₀ ∈ closure (Dynamics.wordMap F c '' O) := by
          rw [← hxy]
          exact image_closure_subset_closure_image (hword_cont c) (mem_image_of_mem _ (hA_cl hyA))
        exact Set.disjoint_left.mp (hdisj_cw.closure_left (hword_open (a :: q) O hO_open))
          hmem_c ⟨x₀, hx₀O, rfl⟩
      have htile_sub : topTile hw hinv (Dynamics.seqRestrict i (k + 1)) (a :: q) ⊆
          invWordMap hinv (Dynamics.seqRestrict i k) '' (hw.attractor : Set X) :=
        hsub.trans (topTile_subset_image_attractor hw hinv _ _)
      have hx_in := htile_sub ⟨Dynamics.wordMap F (a :: q) x₀, hmem_pi, rfl⟩
      rw [Dynamics.seqRestrict_succ_append, invWordMap_append, invWordMap_singleton] at hx_in
      simp only [Function.comp_apply] at hx_in
      obtain ⟨y, hy_inv, hy_eq⟩ := hx_in
      have hy_eq' : y = invBranch hinv (i k) (Dynamics.wordMap F (a :: q) x₀) :=
        (bijective_invWordMap hinv (Dynamics.seqRestrict i k)).1 hy_eq
      rw [hy_eq'] at hy_inv
      have hF_mem : F a (Dynamics.wordMap F q x₀) ∈ F (i k) '' (hw.attractor : Set X) :=
        ⟨_, hy_inv, by
          rw [← Function.comp_apply (f := F a), ← Dynamics.wordMap_cons,
            F_invBranch_apply hinv (i k)]⟩
      obtain ⟨w_i, hw_iA, hw_ieq⟩ := hF_mem
      have hdisj_ai : Disjoint (F a '' O) (F (i k) '' O) := hO_disj (by simpa using hhead)
      have hmem_a : F a (Dynamics.wordMap F q x₀) ∈ F a '' O :=
        ⟨Dynamics.wordMap F q x₀,
          Dynamics.ifsCell_subset_of_mapsTo hO_maps q ⟨x₀, hx₀O, rfl⟩, rfl⟩
      have hmem_i : F a (Dynamics.wordMap F q x₀) ∈ closure (F (i k) '' O) := by
        rw [← hw_ieq]
        exact image_closure_subset_closure_image (hw.continuous (i k))
          (mem_image_of_mem _ (hA_cl hw_iA))
      exact Set.disjoint_left.mp (hdisj_ai.symm.closure_left (hopen a O hO_open)) hmem_i hmem_a
  have hstep := topPartialTiling_succ_eq_cancelling_union_noncancelling hw hinv i k
  refine ⟨h1, h2, fun P hP ↦ ?_⟩
  obtain ⟨C, ⟨hC_canc, hC_sub⟩, hC_uniq⟩ := h1 P hP
  refine ⟨C, ⟨hstep.1 ▸ Or.inl hC_canc, hC_sub⟩, fun C' ⟨hC'_mem, hC'_sub⟩ ↦ ?_⟩
  rw [hstep.1, mem_union] at hC'_mem
  rcases hC'_mem with hC'_canc | hC'_non
  · exact hC_uniq C' ⟨hC'_canc, hC'_sub⟩
  · exact (h2 C' hC'_non P hP hC'_sub).elim

/-- `cantorReflectionSimilitudeIFS n` satisfies `SatisfiesStrongOSC` for every $n \in \mathbb{N}$
(witnessed by the open unit cube $(0, 1)^{n+1}$ containing the attractor point
$(3/4, \dots, 3/4)$). -/
theorem satisfiesStrongOSC_cantorReflectionSimilitudeIFS (n : ℕ) :
    SatisfiesStrongOSC (cantorReflectionSimilitudeIFS n).isHyperbolicIFS_branch := by
  let O : Set Euc[n + 1] := {x | ∀ k : Fin (n + 1), x k ∈ Ioo (0 : ℝ) 1}
  have hO_open : IsOpen O := by
    have heq : O = ⋂ k : Fin (n + 1), (fun x : Euc[n + 1] ↦ x k) ⁻¹' Ioo 0 1 := by
      ext x; simp [O]
    rw [heq]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ k)
  have h0_step : (cantorReflectionSimilitudeIFS n).branch 0 0 = 0 := by
    ext k; rw [cantorReflectionSimilitudeIFS_branch_zero_coord]; simp
  have h0_mem : (0 : Euc[n + 1]) ∈ (cantorReflectionSimilitudeIFS n).attractor := by
    have htend := tendsto_wordMap_seqRestrict_ifsCodingMap
      (cantorReflectionSimilitudeIFS n).isHyperbolicIFS_branch
      (fun _ : ℕ ↦ (0 : Fin 2)) (0 : Euc[n + 1])
    have hconst : (fun N : ℕ ↦ Dynamics.wordMap (cantorReflectionSimilitudeIFS n).branch
        (Dynamics.seqRestrict (fun _ : ℕ ↦ (0 : Fin 2)) N) (0 : Euc[n + 1])) =
        fun _ ↦ (0 : Euc[n + 1]) := by
      funext N; induction N with
      | zero => rfl
      | succ N ih =>
        rw [Dynamics.seqRestrict_succ_append, Dynamics.wordMap_append, Function.comp_apply,
          Dynamics.wordMap_singleton, h0_step, ih]
    rw [hconst] at htend
    rw [← tendsto_nhds_unique htend tendsto_const_nhds]
    exact ifsCodingMap_mem_attractor _ _
  let p₁ : Euc[n + 1] := (cantorReflectionSimilitudeIFS n).branch 1 0
  let c : Euc[n + 1] := (cantorReflectionSimilitudeIFS n).branch 1 p₁
  have hc_mem : c ∈ O ∩ (cantorReflectionSimilitudeIFS n).attractor := by
    refine ⟨fun k ↦ ?_,
      (cantorReflectionSimilitudeIFS n).isInvariantSet_attractor.mapsTo 1
        ((cantorReflectionSimilitudeIFS n).isInvariantSet_attractor.mapsTo 1 h0_mem)⟩
    simp only [c, p₁, cantorReflectionSimilitudeIFS_branch_one_coord, PiLp.zero_apply]
    norm_num
  refine ⟨O, hO_open, ⟨c, hc_mem⟩, ?_, ?_⟩
  · rintro i _ ⟨x, hx, rfl⟩ k; have hxk := hx k
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [cantorReflectionSimilitudeIFS_branch_zero_coord]
      exact ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
    · rw [cantorReflectionSimilitudeIFS_branch_one_coord]
      exact ⟨by linarith [hxk.2], by linarith [hxk.1]⟩
  · intro i j hij; rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hx0 := hx 0; have hy0 := hy 0
    have heq := congr_arg (fun z : Euc[n + 1] ↦ z 0) hxy
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact hij rfl
    · rw [cantorReflectionSimilitudeIFS_branch_one_coord,
        cantorReflectionSimilitudeIFS_branch_zero_coord] at heq; linarith [hx0.2, hy0.2]
    · rw [cantorReflectionSimilitudeIFS_branch_zero_coord,
        cantorReflectionSimilitudeIFS_branch_one_coord] at heq; linarith [hx0.2, hy0.2]
    · exact hij rfl

/-- Non-degenerate instantiation of `strichartz_topTiling_step_of_strongOSC` on
`cantorReflectionSimilitudeIFS n`: every level-$k$ top tile contains a unique level-$(k+1)$
top tile. -/
theorem cantorReflectionSimilitudeIFS_strongOSC_topTiling_step (n : ℕ)
    (i : ℕ → Fin 2) (k : ℕ) :
    ∀ P ∈ topPartialTiling (cantorReflectionSimilitudeIFS n).isHyperbolicIFS_branch
      (cantorReflectionSimilitudeIFS n).bijective_branch i k,
      ∃! C ∈ topPartialTiling (cantorReflectionSimilitudeIFS n).isHyperbolicIFS_branch
        (cantorReflectionSimilitudeIFS n).bijective_branch i (k + 1), C ⊆ P :=
  (strichartz_topTiling_step_of_strongOSC
    (cantorReflectionSimilitudeIFS n).isHyperbolicIFS_branch
    (cantorReflectionSimilitudeIFS n).bijective_branch
    (cantorReflectionSimilitudeIFS n).isOpenMap_branch
    (satisfiesStrongOSC_cantorReflectionSimilitudeIFS n) i k).2.2

end TopTilingStep

/-! ### 5. The $\overline{1}$ Top Tiling Theorem -/

section OneBarTopTiling

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
  [Finite ι] [LinearOrder ι] [Nonempty ι] {F : ι → X → X}

/-- The full top tiling $\Pi_{\mathrm{top}}(\overline{1}) = \bigcup_{k=0}^\infty
\Pi_{\mathrm{top}}(\overline{1}|_k)$ associated with $\overline{1} =
\mathrm{constMinTopSeq}\,\iota$. -/
noncomputable def onebarTopTiling (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) : Set (Set X) :=
  ⋃ k : ℕ, topPartialTiling hw hinv (constMinTopSeq ι) k

lemma onebarTopTiling_def (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) :
    onebarTopTiling hw hinv = ⋃ k : ℕ, topPartialTiling hw hinv (constMinTopSeq ι) k := rfl

/-- Nested inclusion $\Pi_{\mathrm{top}}(\overline{1}|_k) \subseteq
\Pi_{\mathrm{top}}(\overline{1}|_{k+1})$ for all $k \in \mathbb{N}$. -/
theorem topPartialTiling_constMinTopSeq_subset_succ (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (k : ℕ) :
    topPartialTiling hw hinv (constMinTopSeq ι) k ⊆
      topPartialTiling hw hinv (constMinTopSeq ι) (k + 1) :=
  fun _ hT ↦ (topPartialTiling_succ_eq_cancelling_union_noncancelling hw hinv
    (constMinTopSeq ι) k).1 ▸ Or.inl (strichartz_topTiling_step_of_minTopIndex hw hinv rfl _ hT)

/-- Monotonicity $k_1 \le k_2 \implies \Pi_{\mathrm{top}}(\overline{1}|_{k_1}) \subseteq
\Pi_{\mathrm{top}}(\overline{1}|_{k_2})$. -/
theorem monotone_topPartialTiling_constMinTopSeq (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) :
    Monotone (topPartialTiling hw hinv (constMinTopSeq ι)) :=
  monotone_nat_of_le_succ (topPartialTiling_constMinTopSeq_subset_succ hw hinv)

/-- $\Pi_{\mathrm{top}}(\overline{1}) = \bigcup_{k=1}^\infty \Pi_{\mathrm{top}}(\overline{1}|_k)$
(indexed over positive depths $k + 1$). -/
theorem onebarTopTiling_eq_iUnion_succ (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) :
    onebarTopTiling hw hinv = ⋃ k : ℕ, topPartialTiling hw hinv (constMinTopSeq ι) (k + 1) := by
  refine Subset.antisymm (iUnion_subset fun k ↦ ?_)
    (iUnion_subset fun k ↦ subset_iUnion _ (k + 1))
  cases k with
  | zero =>
    exact (topPartialTiling_constMinTopSeq_subset_succ hw hinv 0).trans
      (subset_iUnion (fun m : ℕ ↦ topPartialTiling hw hinv (constMinTopSeq ι) (m + 1)) 0)
  | succ m =>
    exact subset_iUnion (fun m : ℕ ↦ topPartialTiling hw hinv (constMinTopSeq ι) (m + 1)) m

/-- Exact new-tile shell $\Pi_{\mathrm{top}}(\overline{1}|_{k+1}) \setminus
\Pi_{\mathrm{top}}(\overline{1}|_k) = \{\mathrm{tile}(\overline{1}|_{k+1} . w) \mid w \in
\Sigma_{\mathrm{top}, k+1},\, w_0 \ne i_{\min}\}$. -/
theorem topPartialTiling_constMinTopSeq_succ_diff_eq (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (k : ℕ) :
    topPartialTiling hw hinv (constMinTopSeq ι) (k + 1) \
        topPartialTiling hw hinv (constMinTopSeq ι) k =
      noncancellingTopTiles hw hinv (constMinTopSeq ι) k := by
  ext T; simp only [Set.mem_sdiff]
  constructor
  · rintro ⟨hT_succ, hT_not⟩
    rw [(topPartialTiling_succ_eq_cancelling_union_noncancelling hw hinv
      (constMinTopSeq ι) k).1, mem_union] at hT_succ
    rcases hT_succ with ⟨w, ⟨hw_mem, hhead⟩, rfl⟩ | hT_non
    · cases w with
      | nil => simp at hhead
      | cons a p =>
        simp only [constMinTopSeq_apply, List.head?_cons, Option.some.injEq] at hhead; subst hhead
        have hp_mem : p ∈ truncatedTopAddressSet hw k :=
          (minTopIndex_cons_mem_truncatedTopAddressSet_iff hw (hinv (minTopIndex ι)).1).mp hw_mem
        exfalso; apply hT_not; dsimp only
        rw [topTile_succ_minTopIndex_cons hw hinv (constMinTopSeq_apply (ι := ι) k) p]
        exact ⟨p, hp_mem, rfl⟩
    · exact hT_non
  · rintro ⟨w, ⟨hw_mem, hhead⟩, rfl⟩
    refine ⟨⟨w, hw_mem, rfl⟩, ?_⟩
    rintro ⟨p, hp_mem, heq⟩
    have heq' : topTile hw hinv (Dynamics.seqRestrict (constMinTopSeq ι) (k + 1))
        (minTopIndex ι :: p) =
      topTile hw hinv (Dynamics.seqRestrict (constMinTopSeq ι) (k + 1)) w :=
      (topTile_succ_minTopIndex_cons hw hinv (constMinTopSeq_apply (ι := ι) k) p).trans heq
    have hne_c :
        (topTile hw hinv (Dynamics.seqRestrict (constMinTopSeq ι) (k + 1)) w).Nonempty := by
      rw [nonempty_topTile_iff, length_of_mem_truncatedTopAddressSet hw hw_mem]; exact hw_mem
    rcases hne_c with ⟨x, hx⟩
    have hw_eq : minTopIndex ι :: p = w := by
      by_contra hne_w
      exact Set.disjoint_left.mp
        (disjoint_topTile_of_ne hw hinv _
          (by simp [length_of_mem_truncatedTopAddressSet hw hp_mem,
            length_of_mem_truncatedTopAddressSet hw hw_mem]) hne_w)
        (heq' ▸ hx) hx
    exact hhead (by simp [← hw_eq])

/-- **Theorem 7**: for any invertible contractive similitude IFS on
$\mathbb{R}^n$, $\Pi_{\mathrm{top}}(\overline{1})$ is a well-defined pairwise-disjoint tiling of
$\mathcal{A}(\overline{1})$:
1. $\Pi_{\mathrm{top}}(\overline{1}|_k) \subseteq \Pi_{\mathrm{top}}(\overline{1}|_{k+1})$ for all
   $k \in \mathbb{N}$ and $\Pi_{\mathrm{top}}(\overline{1}) = \bigcup_{k=1}^\infty
   \Pi_{\mathrm{top}}(\overline{1}|_k)$;
2. Every tile in $\Pi_{\mathrm{top}}(\overline{1})$ is nonempty and distinct tiles are pairwise
   disjoint;
3. $\bigcup \Pi_{\mathrm{top}}(\overline{1}) = \mathcal{A}(\overline{1})$;
4. Every tile $T \in \Pi_{\mathrm{top}}(\overline{1})$ is either $T = A = \mathrm{tile}([], [])$
   ($k = 0$) or $T = \mathrm{tile}(\overline{1}|_k . w)$ for some $k \ge 1$ and $w \in
   \Sigma_{\mathrm{top}, k}$ with $w_0 \ne i_{\min}$. -/
theorem onebar_topTiling_theorem {n : ℕ} (F : SimilitudeIFS ι n) :
    let hw := F.isHyperbolicIFS_branch
    let hinv := F.bijective_branch
    let tilings := onebarTopTiling hw hinv
    (∀ k : ℕ, topPartialTiling hw hinv (constMinTopSeq ι) k ⊆
      topPartialTiling hw hinv (constMinTopSeq ι) (k + 1)) ∧
    tilings = ⋃ k : ℕ, topPartialTiling hw hinv (constMinTopSeq ι) (k + 1) ∧
    (∀ T ∈ tilings, T.Nonempty) ∧
    tilings.PairwiseDisjoint id ∧
    ⋃₀ tilings = F.fractalBlowup (constMinTopSeq ι) ∧
    (∀ T ∈ tilings, T = F.attractor ∨
      ∃ (k : ℕ) (w : Dynamics.Word ι), 1 ≤ k ∧ w ∈ truncatedTopAddressSet hw k ∧
        w.head? ≠ some (minTopIndex ι) ∧
        T = topTile hw hinv (Dynamics.seqRestrict (constMinTopSeq ι) k) w) := by
  dsimp only
  set hw := F.isHyperbolicIFS_branch
  set hinv := F.bijective_branch
  refine ⟨topPartialTiling_constMinTopSeq_subset_succ hw hinv,
    onebarTopTiling_eq_iUnion_succ hw hinv, ?_, ?_, ?_, ?_⟩
  · intro T hT; obtain ⟨k, hk⟩ := mem_iUnion.mp hT
    exact nonempty_of_mem_topPartialTiling hw hinv hk
  · intro T₁ hT₁ T₂ hT₂ hne
    obtain ⟨k₁, hk₁⟩ := mem_iUnion.mp hT₁
    obtain ⟨k₂, hk₂⟩ := mem_iUnion.mp hT₂
    let K := max k₁ k₂
    exact pairwiseDisjoint_topPartialTiling hw hinv (constMinTopSeq ι) K
      (monotone_topPartialTiling_constMinTopSeq hw hinv (le_max_left k₁ k₂) hk₁)
      (monotone_topPartialTiling_constMinTopSeq hw hinv (le_max_right k₁ k₂) hk₂) hne
  · rw [onebarTopTiling_eq_iUnion_succ, sUnion_iUnion, SimilitudeIFS.fractalBlowup_def]
    exact iUnion_congr fun k ↦ sUnion_topPartialTiling_eq_blowupLevel F (constMinTopSeq ι) (k + 1)
  · intro T hT; obtain ⟨k, hk⟩ := mem_iUnion.mp hT
    induction k with
    | zero =>
      rw [topPartialTiling_zero, mem_singleton_iff] at hk
      exact Or.inl hk
    | succ k ih =>
      by_cases hk_prev : T ∈ topPartialTiling hw hinv (constMinTopSeq ι) k
      · exact ih hk_prev
      · obtain ⟨w, ⟨hw_mem, hhead⟩, rfl⟩ :=
          (Set.ext_iff.mp (topPartialTiling_constMinTopSeq_succ_diff_eq hw hinv k) T).mp
            ⟨hk, hk_prev⟩
        exact Or.inr ⟨k + 1, w, Nat.le_add_left 1 k, hw_mem, hhead, rfl⟩

end OneBarTopTiling

/-! ### 6. Full-Space Blowups under Nonempty Interior and Cantor Counterexample -/

section DisjunctiveBlowup

variable {ι : Type*} {n : ℕ}

/-- If the attractor $A$ of a similitude IFS on $\mathbb{R}^n$ has nonempty interior
($\mathrm{int}(A) \ne \emptyset$) and $\mathbf{i} : \mathbb{N} \to \iota$ is disjunctive, then
$\mathcal{A}(\mathbf{i}) = \mathbb{R}^n$. -/
theorem fractalBlowup_eq_univ_of_isDisjunctiveSeq_of_nonempty_interior [Finite ι] [Nonempty ι]
    (F : SimilitudeIFS ι n) (hU : (interior F.attractor).Nonempty)
    {i : ℕ → ι} (hi : IsDisjunctiveSeq i) :
    F.fractalBlowup i = Set.univ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨a₀, ha₀_int⟩ := hU
  have ha₀A : a₀ ∈ F.attractor := interior_subset ha₀_int
  obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp isOpen_interior a₀ ha₀_int
  obtain ⟨j, hj⟩ := surjective_ifsCodingMap_onto_attractor F.isHyperbolicIFS_branch ⟨a₀, ha₀A⟩
  have hj_val : ifsCodingMap F.isHyperbolicIFS_branch j = a₀ := congr_arg Subtype.val hj
  let R : ℝ := dist x a₀ + Metric.diam F.attractor + 1
  have hR_pos : 0 < R := by
    have hd : 0 ≤ Metric.diam F.attractor := Metric.diam_nonneg
    have hx : 0 ≤ dist x a₀ := dist_nonneg
    linarith
  have hlim := tendsto_wordMap_seqRestrict_ifsCodingMap F.isHyperbolicIFS_branch j a₀
  rw [hj_val] at hlim
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) hR_pos) F.maxRatio_lt_one
  let k : ℕ := max 1 (max N₁ N₂)
  have hk_pos : 1 ≤ k := le_max_left _ _
  have hk₁ : N₁ ≤ k := (le_max_left N₁ N₂).trans (le_max_right _ _)
  have hk₂ : N₂ ≤ k := (le_max_right N₁ N₂).trans (le_max_right _ _)
  let u : Dynamics.Word ι := Dynamics.seqRestrict j k
  obtain ⟨l, hl⟩ := hi u.reverse
  let N : ℕ := l + u.reverse.length
  have hN_pos : 1 ≤ N := by
    have : 1 ≤ u.reverse.length := by simp [u, Dynamics.length_seqRestrict, hk_pos]
    omega
  have hseqN : Dynamics.seqRestrict i N = Dynamics.seqRestrict i l ++ u.reverse := by
    have hsplit : Dynamics.seqRestrict i (l + u.reverse.length) =
        Dynamics.seqRestrict i l ++
          Dynamics.seqRestrict (Dynamics.seqShift^[l] i) u.reverse.length := by
      clear hl; generalize u.reverse.length = m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← Nat.add_assoc, Dynamics.seqRestrict_succ_append, ih, List.append_assoc,
          Dynamics.seqRestrict_succ_append, Dynamics.seqShift_iterate, Nat.add_comm l m]
    simpa only [N, hl] using hsplit
  let v : Dynamics.Word ι := (Dynamics.seqRestrict i l).reverse
  have hrev_eq : (Dynamics.seqRestrict i N).reverse = u ++ v := by
    rw [hseqN, List.reverse_append, List.reverse_reverse]
  have hdist_v : dist (Dynamics.wordMap F.branch v x) a₀ < R := by
    have hvaA : Dynamics.wordMap F.branch v a₀ ∈ F.attractor :=
      F.isInvariantSet_attractor.wordMap_image_subset v ⟨a₀, ha₀A, rfl⟩
    have hsim_v := F.isEuclideanSimilarityWith_wordMap v
    have hprod_le : Dynamics.wordProd F.ratio v ≤ 1 := by
      rw [← F.maxRatio_rpow_wordEta]
      refine Real.rpow_le_one F.maxRatio_pos.le F.maxRatio_lt_one.le ?_
      clear hsim_v hvaA; induction v with
      | nil => simp
      | cons a w ih =>
        rw [SimilitudeIFS.wordEta_cons]
        linarith [F.one_le_ratioExp a]
    calc dist (Dynamics.wordMap F.branch v x) a₀
        ≤ dist (Dynamics.wordMap F.branch v x) (Dynamics.wordMap F.branch v a₀) +
            dist (Dynamics.wordMap F.branch v a₀) a₀ := dist_triangle _ _ _
      _ = Dynamics.wordProd F.ratio v * dist x a₀ +
            dist (Dynamics.wordMap F.branch v a₀) a₀ := by rw [hsim_v.dist_eq]
      _ ≤ 1 * dist x a₀ + Metric.diam F.attractor :=
          add_le_add (mul_le_mul_of_nonneg_right hprod_le dist_nonneg)
            (Metric.dist_le_diam_of_mem F.isCompact_attractor.isBounded hvaA ha₀A)
      _ < R := by simp only [R, one_mul]; linarith
  have hdist_u : dist (Dynamics.wordMap F.branch u (Dynamics.wordMap F.branch v x)) a₀ < ε := by
    have hsim_u := F.isEuclideanSimilarityWith_wordMap u
    have hprod_u : Dynamics.wordProd F.ratio u ≤ F.maxRatio ^ k := by
      have hlen_u : u.length = k := Dynamics.length_seqRestrict j k
      rw [← hlen_u]
      induction u with
      | nil => simp
      | cons a w ih =>
        rw [Dynamics.wordProd_cons, List.length_cons, pow_succ']
        have hw_nonneg : 0 ≤ Dynamics.wordProd F.ratio w := by
          clear ih; induction w with
          | nil => simp
          | cons b s ihs =>
            rw [Dynamics.wordProd_cons]
            exact mul_nonneg (F.ratio_pos b).le ihs
        exact mul_le_mul (F.ratio_le_maxRatio a) ih hw_nonneg F.maxRatio_pos.le
    have hpow_lt : F.maxRatio ^ k * R < ε / 2 := by
      have hpow_le : F.maxRatio ^ k ≤ F.maxRatio ^ N₂ :=
        pow_le_pow_of_le_one F.maxRatio_pos.le F.maxRatio_lt_one.le hk₂
      calc F.maxRatio ^ k * R
          ≤ F.maxRatio ^ N₂ * R := mul_le_mul_of_nonneg_right hpow_le hR_pos.le
        _ < (ε / 2 / R) * R := mul_lt_mul_of_pos_right hN₂ hR_pos
        _ = ε / 2 := div_mul_cancel₀ _ hR_pos.ne'
    calc dist (Dynamics.wordMap F.branch u (Dynamics.wordMap F.branch v x)) a₀
        ≤ dist (Dynamics.wordMap F.branch u (Dynamics.wordMap F.branch v x))
              (Dynamics.wordMap F.branch u a₀) +
            dist (Dynamics.wordMap F.branch u a₀) a₀ := dist_triangle _ _ _
      _ = Dynamics.wordProd F.ratio u * dist (Dynamics.wordMap F.branch v x) a₀ +
            dist (Dynamics.wordMap F.branch u a₀) a₀ := by rw [hsim_u.dist_eq]
      _ ≤ F.maxRatio ^ k * R + dist (Dynamics.wordMap F.branch u a₀) a₀ :=
          add_le_add (mul_le_mul (le_rfl) hdist_v.le dist_nonneg
            (pow_nonneg F.maxRatio_pos.le _) |>.trans'
            (mul_le_mul_of_nonneg_right hprod_u dist_nonneg)) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add hpow_lt (hN₁ k hk₁)
      _ = ε := add_halves ε
  rw [SimilitudeIFS.mem_fractalBlowup_iff]
  refine ⟨N, hN_pos, ?_⟩
  rw [hrev_eq, Dynamics.wordMap_append, Function.comp_apply]
  exact interior_subset (hball_ε (Metric.mem_ball.mpr hdist_u))

/-- Unconditional non-degenerate joint-hypothesis witness for
`fractalBlowup_eq_univ_of_isDisjunctiveSeq_of_nonempty_interior`: for the unit-interval dyadic
similitude IFS `dyadicCubeSimilitudeIFS 1`, the attractor $[0, 1]$ has nonempty interior and there
exists a disjunctive address $\mathbf{i}$ whose fractal blowup is all of $\mathbb{R}^1$. -/
theorem exists_isDisjunctiveSeq_dyadicCube_one_fractalBlowup_eq_univ :
    ∃ i : ℕ → (Fin 1 → Fin 2),
      IsDisjunctiveSeq i ∧ (dyadicCubeSimilitudeIFS 1).fractalBlowup i = Set.univ := by
  let K : Set Euc[1] := {x : Euc[1] | x 0 ∈ Icc (0 : ℝ) 1}
  have hK_closed : IsClosed K := isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
  have hK_bdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : Euc[1])) (r := 1)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs,
      abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hK_ne : K.Nonempty := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)), by simp [K]⟩
  have hK_inv : IsInvariantSet (dyadicCubeSimilitudeIFS 1).branch K := by
    rw [isInvariantSet_iff]; refine Subset.antisymm (iUnion_subset ?_) fun y hy ↦ ?_
    · rintro ε _ ⟨x, hx, rfl⟩
      change (dyadicCubeSimilitudeIFS 1).branch ε x 0 ∈ Icc (0 : ℝ) 1
      rw [dyadicCubeSimilitudeIFS_branch_coord]
      rcases Fin.exists_fin_two.mp ⟨ε 0, rfl⟩ with h0 | h1
      · rw [h0]; simp; constructor <;> linarith [hx.1, hx.2]
      · rw [h1]; simp; constructor <;> linarith [hx.1, hx.2]
    · by_cases hy_half : y 0 ≤ 1 / 2
      · let ε : Fin 1 → Fin 2 := fun _ ↦ 0
        let x : Euc[1] := WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * y 0)
        refine mem_iUnion.mpr ⟨ε, x, ⟨by simp [x]; linarith [hy.1], by simp [x]; linarith⟩, ?_⟩
        ext k; fin_cases k; rw [dyadicCubeSimilitudeIFS_branch_coord]; simp [ε, x]
      · let ε : Fin 1 → Fin 2 := fun _ ↦ 1
        let x : Euc[1] := WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * y 0 - 1)
        refine mem_iUnion.mpr ⟨ε, x, ⟨by simp [x]; linarith, by simp [x]; linarith [hy.2]⟩, ?_⟩
        ext k; fin_cases k; rw [dyadicCubeSimilitudeIFS_branch_coord]; simp [ε, x]; ring
  have hA_eq : (dyadicCubeSimilitudeIFS 1).attractor = K :=
    (eq_attractor_of_isCompact_of_isInvariantSet (dyadicCubeSimilitudeIFS 1).isHyperbolicIFS_branch
      (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd) hK_ne hK_inv).symm
  have hU_int : (interior (dyadicCubeSimilitudeIFS 1).attractor).Nonempty := by
    rw [hA_eq]
    have hsub : (fun x : Euc[1] ↦ x 0) ⁻¹' Ioo (0 : ℝ) 1 ⊆ K := fun _ hx ↦ Ioo_subset_Icc_self hx
    exact ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)),
      interior_maximal hsub (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0))
        (by change (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1; norm_num)⟩
  obtain ⟨i, hi⟩ := nonempty_disjunctiveSeqSet (Fin 1 → Fin 2)
  exact ⟨i, hi, fractalBlowup_eq_univ_of_isDisjunctiveSeq_of_nonempty_interior _ hU_int hi⟩

/-- Concrete one-dimensional middle-thirds Cantor `SimilitudeIFS` on `EuclideanSpace ℝ (Fin 1)`
with branches $f_0(x) = x/3$ and $f_1(x) = x/3 + 2/3$. -/
noncomputable def cantorThirdsSimilitudeIFS : SimilitudeIFS (Fin 2) 1 :=
  homothetySimilitudeIFS (r := 1 / 3) (by norm_num) (by norm_num)
    (fun i : Fin 2 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if i = 0 then (0 : ℝ) else 2 / 3))

private def IsMiddleThirdGap (x : ℝ) : Prop :=
  ∃ (m : ℕ) (k : ℤ), 1 ≤ m ∧ (3 : ℝ) ^ m * x ∈ Ioo (3 * (k : ℝ) + 1) (3 * (k : ℝ) + 2)

private lemma isMiddleThirdGap_div_three {x : ℝ} (hx : IsMiddleThirdGap x) :
    IsMiddleThirdGap (x / 3) := by
  rcases hx with ⟨m, k, hm, hmem⟩
  refine ⟨m + 1, k, Nat.le_add_left 1 m, ?_⟩
  have heq : (3 : ℝ) ^ (m + 1) * (x / 3) = (3 : ℝ) ^ m * x := by
    rw [pow_succ]; ring
  rwa [heq]

private lemma isMiddleThirdGap_div_three_add_two_thirds {x : ℝ} (hx : IsMiddleThirdGap x) :
    IsMiddleThirdGap (x / 3 + 2 / 3) := by
  rcases hx with ⟨m, k, hm, hmem⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ⟨r + 2, k + 2 * (3 : ℤ) ^ r, by omega, ?_⟩
  have heq : (3 : ℝ) ^ (r + 2) * (x / 3 + 2 / 3) =
      (3 : ℝ) ^ (r + 1) * x + 6 * (3 : ℝ) ^ r := by
    rw [pow_succ (3 : ℝ) (r + 1), pow_succ (3 : ℝ) r]; ring
  rw [heq]; push_cast
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma not_isMiddleThirdGap_of_mem_cantorThirds_attractor {y : Euc[1]}
    (hy : y ∈ cantorThirdsSimilitudeIFS.attractor) : ¬ IsMiddleThirdGap (y 0) := by
  let c : Euc[1] := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
  have hsub : cantorThirdsSimilitudeIFS.attractor ⊆ Metric.closedBall c (1 / 2) := by
    let B : NonemptyCompacts Euc[1] :=
      ⟨⟨Metric.closedBall c (1 / 2), isCompact_closedBall c (1 / 2)⟩,
        Metric.nonempty_closedBall.mpr (by norm_num)⟩
    have hle : cantorThirdsSimilitudeIFS.isHyperbolicIFS_branch.attractor ≤ B := by
      refine Dynamics.attractor_le_of_hutchinsonOp_le
        cantorThirdsSimilitudeIFS.isHyperbolicIFS_branch ?_
      intro x hx
      change x ∈ (Dynamics.setHutchinsonOp cantorThirdsSimilitudeIFS.branch B : Set Euc[1]) at hx
      rw [Dynamics.setHutchinsonOp_apply, mem_iUnion] at hx
      obtain ⟨i, z, hz, rfl⟩ := hx
      change z ∈ Metric.closedBall c (1 / 2) at hz
      change cantorThirdsSimilitudeIFS.branch i z ∈ Metric.closedBall c (1 / 2)
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs, abs_le] at hz ⊢
      simp only [c, PiLp.sub_apply] at hz ⊢
      dsimp only [cantorThirdsSimilitudeIFS]
      rw [homothetySimilitudeIFS_branch_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> constructor <;> linarith [hz.1, hz.2]
    exact hle
  rintro ⟨m, k, hm, hmem⟩
  revert y k
  induction m, hm using Nat.le_induction with
  | base =>
    intro y hy k hmem
    rw [← cantorThirdsSimilitudeIFS.iUnion_image_branch_attractor, mem_iUnion] at hy
    obtain ⟨i, z, hzA, rfl⟩ := hy
    have hzB := hsub hzA
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs, abs_le] at hzB
    simp only [c, PiLp.sub_apply] at hzB
    dsimp only [cantorThirdsSimilitudeIFS] at hmem
    rw [homothetySimilitudeIFS_branch_apply] at hmem
    simp only [pow_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Ioo] at hmem
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [↓reduceIte, add_zero] at hmem
      have h3 : (3 : ℝ) * (1 / 3 * z.ofLp 0) = z.ofLp 0 := by ring
      rw [h3] at hmem
      have hk_lt : k < 0 := by
        exact_mod_cast (by linarith [hzB.2, hmem.1] : (k : ℝ) < 0)
      have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      linarith [hzB.1, hmem.2]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte] at hmem
      have h3 : (3 : ℝ) * (1 / 3 * z.ofLp 0 + 2 / 3) = z.ofLp 0 + 2 := by ring
      rw [h3] at hmem
      have hk_lt : k < 1 := by
        exact_mod_cast (by linarith [hzB.2, hmem.1] : (k : ℝ) < 1)
      have hk_le : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
      linarith [hzB.1, hmem.2]
  | succ m hm ih =>
    intro y hy k hmem
    rw [← cantorThirdsSimilitudeIFS.iUnion_image_branch_attractor, mem_iUnion] at hy
    obtain ⟨i, z, hzA, rfl⟩ := hy
    dsimp only [cantorThirdsSimilitudeIFS] at hmem
    rw [homothetySimilitudeIFS_branch_apply] at hmem
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Ioo] at hmem
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [↓reduceIte, add_zero] at hmem
      refine ih hzA k ?_
      have heq : (3 : ℝ) ^ m * z 0 = (3 : ℝ) ^ (m + 1) * ((1 / 3 : ℝ) * z 0) := by
        rw [pow_succ]; ring
      rwa [heq]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte] at hmem
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have heq : (3 : ℝ) ^ (r + 2) * ((1 / 3 : ℝ) * z 0 + 2 / 3) =
          (3 : ℝ) ^ (r + 1) * z 0 + 6 * (3 : ℝ) ^ r := by
        rw [pow_succ (3 : ℝ) (r + 1), pow_succ (3 : ℝ) r]; ring
      rw [heq] at hmem
      refine ih hzA (k - 2 * (3 : ℤ) ^ r) ?_
      push_cast; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Counterexample showing nonempty interior is essential for $\mathcal{A}(\mathbf{i}) =
\mathbb{R}^n$: even though `cantorThirdsSimilitudeIFS` has two branches with distinct fixed points
($0$ and $1$), for **every** $\mathbf{i} : \mathbb{N} \to \mathrm{Fin}\,2$ (including disjunctive
sequences), $(1/2) \notin \mathcal{A}(\mathbf{i})$, so $\mathcal{A}(\mathbf{i}) \ne
\mathbb{R}^1$. -/
theorem cantorThirdsSimilitudeIFS_fractalBlowup_ne_univ (i : ℕ → Fin 2) :
    cantorThirdsSimilitudeIFS.fractalBlowup i ≠ Set.univ := by
  intro huniv
  let p : Euc[1] := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
  have hp : p ∈ cantorThirdsSimilitudeIFS.fractalBlowup i := by rw [huniv]; exact mem_univ p
  rw [SimilitudeIFS.mem_fractalBlowup_iff] at hp
  obtain ⟨j, _, hyA⟩ := hp
  have hgap : ∀ w : Dynamics.Word (Fin 2),
      IsMiddleThirdGap (Dynamics.wordMap cantorThirdsSimilitudeIFS.branch w p 0) := by
    intro w; induction w with
    | nil =>
      refine ⟨1, 0, le_rfl, ?_⟩
      simp [p, mem_Ioo]; norm_num
    | cons a u ih =>
      rw [Dynamics.wordMap_cons, Function.comp_apply]
      let q := Dynamics.wordMap cantorThirdsSimilitudeIFS.branch u p
      change IsMiddleThirdGap (cantorThirdsSimilitudeIFS.branch a q 0)
      have hbr : ∀ b : Fin 2, cantorThirdsSimilitudeIFS.branch b q 0 =
          (1 / 3 : ℝ) * q 0 + (if b = 0 then 0 else 2 / 3) := by
        intro b; dsimp only [cantorThirdsSimilitudeIFS]
        rw [homothetySimilitudeIFS_branch_apply]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hbr a]
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
      · simp only [↓reduceIte, add_zero]
        have hdiv : (1 / 3 : ℝ) * q 0 = q 0 / 3 := by ring
        rw [hdiv]; exact isMiddleThirdGap_div_three ih
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h10, ↓reduceIte]
        have hdiv : (1 / 3 : ℝ) * q 0 + 2 / 3 = q 0 / 3 + 2 / 3 := by ring
        rw [hdiv]; exact isMiddleThirdGap_div_three_add_two_thirds ih
  exact not_isMiddleThirdGap_of_mem_cantorThirds_attractor hyA (hgap _)

end DisjunctiveBlowup

/-! ### 7. Two-Dimensional Overlapping Leaf Similitude IFS -/

section LeafIFSExample

/-- Matrix entry $a = 0.7526 = 3763/5000$ in Equation `(\ref{leafifs})`. -/
noncomputable def leafA : ℝ := 3763 / 5000

/-- Matrix entry $b = 0.2190 = 1095/5000$ in Equation `(\ref{leafifs})`. -/
noncomputable def leafB : ℝ := 1095 / 5000

/-- Common contraction ratio $r = \sqrt{0.7526^2 + 0.2190^2}$ of the two-dimensional leaf IFS
`leafSimilitudeIFS`. -/
noncomputable def leafRatio : ℝ := Real.sqrt (leafA ^ 2 + leafB ^ 2)

lemma leafRatio_pos : 0 < leafRatio :=
  Real.sqrt_pos.mpr (by norm_num [leafA, leafB])

lemma leafRatio_lt_one : leafRatio < 1 := by
  rw [leafRatio, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num [leafA, leafB])

lemma leafRatio_sq : leafRatio ^ 2 = leafA ^ 2 + leafB ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Orthogonal rotation component $U_1$ of `leafSimilitudeIFS` on $\mathbb{R}^2$. -/
noncomputable def leafOrtho₀LinearIsometry : Euc[2] →ₗᵢ[ℝ] Euc[2] where
  toFun x := WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then (leafA / leafRatio) * x 0 - (leafB / leafRatio) * x 1
    else (leafB / leafRatio) * x 0 + (leafA / leafRatio) * x 1
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
      WithLp.ofLp_toLp, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Real.norm_eq_abs, sq_abs]
    have hr_ne : leafRatio ≠ 0 := leafRatio_pos.ne'
    have hsq := leafRatio_sq
    field_simp [hr_ne]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Orthogonal reflection component $U_2$ of `leafSimilitudeIFS` on $\mathbb{R}^2$. -/
noncomputable def leafOrtho₁LinearIsometry : Euc[2] →ₗᵢ[ℝ] Euc[2] where
  toFun x := WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then -(leafA / leafRatio) * x 0 + (leafB / leafRatio) * x 1
    else (leafB / leafRatio) * x 0 + (leafA / leafRatio) * x 1
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
      WithLp.ofLp_toLp, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Real.norm_eq_abs, sq_abs]
    have hr_ne : leafRatio ≠ 0 := leafRatio_pos.ne'
    have hsq := leafRatio_sq
    field_simp [hr_ne]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Linear isometry equivalence $U_1 \in O(2)$ for `leafSimilitudeIFS`. -/
noncomputable def leafOrtho₀ : Euc[2] ≃ₗᵢ[ℝ] Euc[2] where
  toLinearMap := leafOrtho₀LinearIsometry.toLinearMap
  norm_map' := leafOrtho₀LinearIsometry.norm_map'
  invFun x := WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then (leafA / leafRatio) * x 0 + (leafB / leafRatio) * x 1
    else -(leafB / leafRatio) * x 0 + (leafA / leafRatio) * x 1
  left_inv x := by
    have hr_ne : leafRatio ≠ 0 := leafRatio_pos.ne'
    have hsq := leafRatio_sq
    ext i; fin_cases i <;> simp [leafOrtho₀LinearIsometry] <;>
      field_simp [hr_ne] <;> rw [hsq] <;> ring
  right_inv x := by
    have hr_ne : leafRatio ≠ 0 := leafRatio_pos.ne'
    have hsq := leafRatio_sq
    ext i; fin_cases i <;> simp [leafOrtho₀LinearIsometry] <;>
      field_simp [hr_ne] <;> rw [hsq] <;> ring

/-- Linear isometry equivalence $U_2 \in O(2)$ (involution) for `leafSimilitudeIFS`. -/
noncomputable def leafOrtho₁ : Euc[2] ≃ₗᵢ[ℝ] Euc[2] where
  toLinearMap := leafOrtho₁LinearIsometry.toLinearMap
  norm_map' := leafOrtho₁LinearIsometry.norm_map'
  invFun := leafOrtho₁LinearIsometry
  left_inv x := by
    have hr_ne : leafRatio ≠ 0 := leafRatio_pos.ne'
    have hsq := leafRatio_sq
    ext i; fin_cases i <;> simp [leafOrtho₁LinearIsometry] <;>
      field_simp [hr_ne] <;> rw [hsq] <;> ring
  right_inv x := by
    have hr_ne : leafRatio ≠ 0 := leafRatio_pos.ne'
    have hsq := leafRatio_sq
    ext i; fin_cases i <;> simp [leafOrtho₁LinearIsometry] <;>
      field_simp [hr_ne] <;> rw [hsq] <;> ring

private lemma leafOrtho₀_apply (x : Euc[2]) (i : Fin 2) :
    leafOrtho₀ x i =
      if i = 0 then (leafA / leafRatio) * x 0 - (leafB / leafRatio) * x 1
      else (leafB / leafRatio) * x 0 + (leafA / leafRatio) * x 1 := rfl

private lemma leafOrtho₁_apply (x : Euc[2]) (i : Fin 2) :
    leafOrtho₁ x i =
      if i = 0 then -(leafA / leafRatio) * x 0 + (leafB / leafRatio) * x 1
      else (leafB / leafRatio) * x 0 + (leafA / leafRatio) * x 1 := rfl

/-- Concrete two-dimensional overlapping leaf `SimilitudeIFS` from Equation `(\ref{leafifs})`:
$$f_1(x, y) = (0.7526 x - 0.2190 y + 0.2474,\; 0.2190 x + 0.7526 y - 0.0726),$$
$$f_2(x, y) = (-0.7526 x + 0.2190 y + 1.0349,\; 0.2190 x + 0.7526 y + 0.0678).$$ -/
noncomputable def leafSimilitudeIFS : SimilitudeIFS (Fin 2) 2 where
  ratio _ := leafRatio
  ortho i := if i = 0 then leafOrtho₀ else leafOrtho₁
  trans i := if i = 0 then
    WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then (2474 / 10000 : ℝ) else -(726 / 10000)
  else
    WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then (10349 / 10000 : ℝ) else 678 / 10000
  ratio_pos _ := leafRatio_pos
  ratio_lt_one _ := leafRatio_lt_one

/-- Exact coordinate formula for the first branch $f_1$ of `leafSimilitudeIFS`. -/
theorem leafSimilitudeIFS_branch_zero_apply (x : Euc[2]) :
    leafSimilitudeIFS.branch 0 x 0 =
      (7526 / 10000 : ℝ) * x 0 - (2190 / 10000 : ℝ) * x 1 + 2474 / 10000 ∧
    leafSimilitudeIFS.branch 0 x 1 =
      (2190 / 10000 : ℝ) * x 0 + (7526 / 10000 : ℝ) * x 1 - 726 / 10000 := by
  have hr_ne : leafRatio ≠ 0 := leafRatio_pos.ne'
  dsimp only [leafSimilitudeIFS, SimilitudeIFS.branch_apply]
  simp only [↓reduceIte, leafOrtho₀_apply, show (1 : Fin 2) ≠ 0 by decide, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  constructor
  · have h1 : leafRatio * (leafA / leafRatio * x 0 - leafB / leafRatio * x 1) =
        leafA * x 0 - leafB * x 1 := by field_simp [hr_ne]
    rw [h1]; norm_num [leafA, leafB]
  · have h2 : leafRatio * (leafB / leafRatio * x 0 + leafA / leafRatio * x 1) =
        leafB * x 0 + leafA * x 1 := by field_simp [hr_ne]
    rw [h2]; norm_num [leafA, leafB]; ring

/-- Exact coordinate formula for the second branch $f_2$ of `leafSimilitudeIFS`. -/
theorem leafSimilitudeIFS_branch_one_apply (x : Euc[2]) :
    leafSimilitudeIFS.branch 1 x 0 =
      -(7526 / 10000 : ℝ) * x 0 + (2190 / 10000 : ℝ) * x 1 + 10349 / 10000 ∧
    leafSimilitudeIFS.branch 1 x 1 =
      (2190 / 10000 : ℝ) * x 0 + (7526 / 10000 : ℝ) * x 1 + 678 / 10000 := by
  have hr_ne : leafRatio ≠ 0 := leafRatio_pos.ne'
  dsimp only [leafSimilitudeIFS, SimilitudeIFS.branch_apply]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, leafOrtho₁_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  constructor
  · have h1 : leafRatio * (-(leafA / leafRatio) * x 0 + leafB / leafRatio * x 1) =
        -leafA * x 0 + leafB * x 1 := by field_simp [hr_ne]
    rw [h1]; norm_num [leafA, leafB]
  · have h2 : leafRatio * (leafB / leafRatio * x 0 + leafA / leafRatio * x 1) =
        leafB * x 0 + leafA * x 1 := by field_simp [hr_ne]
    rw [h2]; norm_num [leafA, leafB]

/-- The two branches of `leafSimilitudeIFS` have distinct fixed points (in fact, $f_1(x) \ne
f_2(x)$ for every $x \in \mathbb{R}^2$). -/
theorem leafSimilitudeIFS_distinct_fixedPoints {p₁ p₂ : Euc[2]}
    (hp₁ : Function.IsFixedPt (leafSimilitudeIFS.branch 0) p₁)
    (hp₂ : Function.IsFixedPt (leafSimilitudeIFS.branch 1) p₂) : p₁ ≠ p₂ := by
  rintro rfl
  have h0 := (leafSimilitudeIFS_branch_zero_apply p₁).2
  have h1 := (leafSimilitudeIFS_branch_one_apply p₁).2
  rw [hp₁] at h0; rw [hp₂] at h1
  linarith

/-- Instantiation of Theorem 7 (`onebar_topTiling_theorem`) on `leafSimilitudeIFS`, yielding the
well-defined nested pairwise-disjoint top tiling $\Pi_{\mathrm{top}}(\overline{1}) =
\bigcup_{k=1}^\infty \Pi_{\mathrm{top}}(\overline{1}|_k)$ of the leaf blowup
$\mathcal{A}(\overline{1})$. -/
theorem leafSimilitudeIFS_onebar_topTiling :
    let hw := leafSimilitudeIFS.isHyperbolicIFS_branch
    let hinv := leafSimilitudeIFS.bijective_branch
    let tilings := onebarTopTiling hw hinv
    (∀ k : ℕ, topPartialTiling hw hinv (constMinTopSeq (Fin 2)) k ⊆
      topPartialTiling hw hinv (constMinTopSeq (Fin 2)) (k + 1)) ∧
    tilings = ⋃ k : ℕ, topPartialTiling hw hinv (constMinTopSeq (Fin 2)) (k + 1) ∧
    (∀ T ∈ tilings, T.Nonempty) ∧
    tilings.PairwiseDisjoint id ∧
    ⋃₀ tilings = leafSimilitudeIFS.fractalBlowup (constMinTopSeq (Fin 2)) := by
  have h := onebar_topTiling_theorem leafSimilitudeIFS
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end LeafIFSExample

end Papers.arxiv_2302_10372
