module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soňa Pavlíková, Daniel Ševčovič, Jozef
   Širáň, "Extreme and statistical properties of eigenvalue indices of simple connected graphs",
   arXiv:2306.06860, https://arxiv.org/abs/2306.06860, DOI:
   https://doi.org/10.1016/j.disc.2023.113635. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

/-!
# Spectral Indices and Perturbed Graph Families

Core spectral index definitions from Section 1 (`paper-clean.tex:76-84`) and parametrized graph
constructions used across the paper, stated on canonical `SimpleGraph`,
`SimpleGraph.adjEigenvalues`, and `SimpleGraph.energy` carriers.

## Main declarations

- **Positive/negative spectrum and eigenvalue indices**: `posSpectrum`, `negSpectrum`,
  `lambdaPlus` (`\lambda_+`), `lambdaMinus` (`\lambda_-`), `spectralGap` (`\Lambda^{gap}`),
  `spectralIndex` (`\Lambda^{ind}`), and `spectralPower` (`\Lambda^{pow}`).
- **Nonemptiness and extremal characterizations**: `posSpectrum_nonempty_of_card_edgeFinset_pos`,
  `negSpectrum_nonempty_of_card_edgeFinset_pos`, `lambdaPlus_mem_posSpectrum`,
  `lambdaMinus_mem_negSpectrum`, `spectralPower_eq_sum_pos_sub_sum_neg`.
- **Isomorphism invariance**: `iso_posSpectrum_eq`, `iso_negSpectrum_eq`, `iso_lambdaPlus_eq`,
  `iso_lambdaMinus_eq`, `iso_spectralGap_eq`, `iso_spectralIndex_eq`, `iso_spectralPower_eq`.
- **Parametrized graph constructions**: `completeBipartitePlusEdge` (`K_{m,m}^{+e}`),
  `joinCliqueDisjointK2` (`K_a \vee (K_2 \sqcup K_2)`), `addUniversalVertex` (`G \vee K_1`),
  and `addPendantVertex`.

## Source correspondence

- `paper-clean.tex:76-84`: definitions of `\sigma_+(A)`, `\sigma_-(A)`, `\lambda_+(A)`,
  `\lambda_-(A)`, `\Lambda^{gap}(A)`, `\Lambda^{ind}(A)`, `\Lambda^{pow}(A)`, and nonemptiness
  of `\sigma_+(A)` and `\sigma_-(A)` from `\sum \lambda_i = 0`.
- `paper-clean.tex:254-266`: `K_{m,m}^{-e}` corresponds to
  `SimpleGraph.completeEquipartiteMinusEdge 2 m`.
- `paper-clean.tex:317-321`: `K_{m,m}^{+e}` (`completeBipartitePlusEdge m`).
- `paper-clean.tex:382-391`: universal-vertex (`addUniversalVertex`) and pendant-vertex
  (`addPendantVertex`) extensions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_06860

/-! ### 1. Positive/Negative Spectra and Spectral Indices -/

section SpectralIndices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of strictly positive real adjacency eigenvalues `σ₊(G) = {λ ∈ σ(G) | λ > 0}` of a
finite simple graph `G`. -/
noncomputable def posSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℝ :=
  {r : ℝ | ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = r ∧ 0 < r}

/-- The set of strictly negative real adjacency eigenvalues `σ₋(G) = {λ ∈ σ(G) | λ < 0}` of a
finite simple graph `G`. -/
noncomputable def negSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℝ :=
  {r : ℝ | ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = r ∧ r < 0}

/-- Definitional unfolding of `posSpectrum`. -/
theorem posSpectrum_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    posSpectrum G = {r : ℝ | ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = r ∧ 0 < r} :=
  rfl

/-- Definitional unfolding of `negSpectrum`. -/
theorem negSpectrum_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    negSpectrum G = {r : ℝ | ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = r ∧ r < 0} :=
  rfl

@[simp, grind =]
theorem mem_posSpectrum_iff (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) :
    r ∈ posSpectrum G ↔ ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = r ∧ 0 < r :=
  Iff.rfl

@[simp, grind =]
theorem mem_negSpectrum_iff (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) :
    r ∈ negSpectrum G ↔ ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = r ∧ r < 0 :=
  Iff.rfl

/-- `posSpectrum G` is finite because `V` is finite. -/
theorem posSpectrum_finite (G : SimpleGraph V) [DecidableRel G.Adj] :
    (posSpectrum G).Finite := by
  refine (Set.finite_range G.adjEigenvalues).subset ?_
  rintro r ⟨i, rfl, -⟩
  exact ⟨i, rfl⟩

/-- `negSpectrum G` is finite because `V` is finite. -/
theorem negSpectrum_finite (G : SimpleGraph V) [DecidableRel G.Adj] :
    (negSpectrum G).Finite := by
  refine (Set.finite_range G.adjEigenvalues).subset ?_
  rintro r ⟨i, rfl, -⟩
  exact ⟨i, rfl⟩

/-- `posSpectrum G` is bounded below. -/
theorem posSpectrum_bddBelow (G : SimpleGraph V) [DecidableRel G.Adj] :
    BddBelow (posSpectrum G) :=
  (posSpectrum_finite G).bddBelow

/-- `negSpectrum G` is bounded above. -/
theorem negSpectrum_bddAbove (G : SimpleGraph V) [DecidableRel G.Adj] :
    BddAbove (negSpectrum G) :=
  (negSpectrum_finite G).bddAbove

/-- `posSpectrum G` is nonempty iff `G` has a strictly positive adjacency eigenvalue. -/
theorem posSpectrum_nonempty_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    (posSpectrum G).Nonempty ↔ ∃ i : Fin (Fintype.card V), 0 < G.adjEigenvalues i :=
  ⟨fun ⟨_, i, h1, h2⟩ ↦ ⟨i, h1 ▸ h2⟩, fun ⟨i, hi⟩ ↦ ⟨G.adjEigenvalues i, i, rfl, hi⟩⟩

/-- `negSpectrum G` is nonempty iff `G` has a strictly negative adjacency eigenvalue. -/
theorem negSpectrum_nonempty_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    (negSpectrum G).Nonempty ↔ ∃ i : Fin (Fintype.card V), G.adjEigenvalues i < 0 :=
  ⟨fun ⟨_, i, h1, h2⟩ ↦ ⟨i, h1 ▸ h2⟩, fun ⟨i, hi⟩ ↦ ⟨G.adjEigenvalues i, i, rfl, hi⟩⟩

private lemma exists_pos_and_neg_adjEigenvalues_of_sq_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : 0 < ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2) :
    (∃ i : Fin (Fintype.card V), 0 < G.adjEigenvalues i) ∧
      (∃ i : Fin (Fintype.card V), G.adjEigenvalues i < 0) := by
  have hzero := G.sum_adjEigenvalues_eq_zero
  constructor
  · by_contra hno
    push Not at hno
    have hall : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := fun i ↦
      le_antisymm (hno i) (by
        by_contra hlt
        have hlt' : G.adjEigenvalues i < 0 := not_le.mp hlt
        have hrest : ∑ j ∈ Finset.univ.erase i, G.adjEigenvalues j ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦ hno j
        have hsum := Finset.add_sum_erase Finset.univ G.adjEigenvalues (Finset.mem_univ i)
        linarith)
    simp [hall] at hpos
  · by_contra hno
    push Not at hno
    have hall : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := fun i ↦
      le_antisymm (by
        by_contra hgt
        have hgt' : 0 < G.adjEigenvalues i := not_le.mp hgt
        have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, G.adjEigenvalues j :=
          Finset.sum_nonneg fun j _ ↦ hno j
        have hsum := Finset.add_sum_erase Finset.univ G.adjEigenvalues (Finset.mem_univ i)
        linarith) (hno i)
    simp [hall] at hpos

omit [DecidableEq V] in
private lemma card_edgeFinset_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) : 0 < G.edgeFinset.card := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ b _ hab _ => exact Finset.card_pos.mpr ⟨s(u, b), (G.mem_edgeFinset).mpr hab⟩

/-- Every finite simple graph with at least one edge has a strictly positive adjacency eigenvalue.
-/
theorem posSpectrum_nonempty_of_card_edgeFinset_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : 0 < G.edgeFinset.card) : (posSpectrum G).Nonempty := by
  rw [posSpectrum_nonempty_iff]
  have hsq : 0 < ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 := by
    rw [G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
    positivity
  exact (exists_pos_and_neg_adjEigenvalues_of_sq_pos G hsq).1

/-- Every finite simple graph with at least one edge has a strictly negative adjacency eigenvalue.
-/
theorem negSpectrum_nonempty_of_card_edgeFinset_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : 0 < G.edgeFinset.card) : (negSpectrum G).Nonempty := by
  rw [negSpectrum_nonempty_iff]
  have hsq : 0 < ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 := by
    rw [G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
    positivity
  exact (exists_pos_and_neg_adjEigenvalues_of_sq_pos G hsq).2

/-- Every connected graph on at least `2` vertices has a nonempty positive adjacency spectrum. -/
theorem posSpectrum_nonempty_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) : (posSpectrum G).Nonempty :=
  posSpectrum_nonempty_of_card_edgeFinset_pos G (card_edgeFinset_pos_of_connected hconn hcard)

/-- Every connected graph on at least `2` vertices has a nonempty negative adjacency spectrum. -/
theorem negSpectrum_nonempty_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) : (negSpectrum G).Nonempty :=
  negSpectrum_nonempty_of_card_edgeFinset_pos G (card_edgeFinset_pos_of_connected hconn hcard)

/-- The least strictly positive adjacency eigenvalue `λ₊(G) = min σ₊(G)` (equal to `0` when
`σ₊(G)` is empty). -/
noncomputable def lambdaPlus (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf (posSpectrum G)

/-- The largest strictly negative adjacency eigenvalue `λ₋(G) = max σ₋(G)` (equal to `0` when
`σ₋(G)` is empty). -/
noncomputable def lambdaMinus (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup (negSpectrum G)

/-- The **spectral gap** (HOMO–LUMO separation gap) `Λ^{gap}(G) = λ₊(G) - λ₋(G)`. -/
noncomputable def spectralGap (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  lambdaPlus G - lambdaMinus G

/-- The **spectral index** (HOMO–LUMO index) `Λ^{ind}(G) = max |λ₊(G)| |λ₋(G)|`. -/
noncomputable def spectralIndex (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  max |lambdaPlus G| |lambdaMinus G|

/-- The **spectral power** (graph energy) `Λ^{pow}(G) = ∑ i, |λᵢ(G)| = G.energy`. -/
noncomputable def spectralPower (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.energy

/-- Definitional unfolding of `lambdaPlus`. -/
theorem lambdaPlus_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    lambdaPlus G = sInf (posSpectrum G) := rfl

/-- Definitional unfolding of `lambdaMinus`. -/
theorem lambdaMinus_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    lambdaMinus G = sSup (negSpectrum G) := rfl

/-- Definitional unfolding of `spectralGap`. -/
theorem spectralGap_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    spectralGap G = lambdaPlus G - lambdaMinus G := rfl

/-- Definitional unfolding of `spectralIndex`. -/
theorem spectralIndex_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    spectralIndex G = max |lambdaPlus G| |lambdaMinus G| := rfl

/-- Definitional unfolding of `spectralPower`. -/
theorem spectralPower_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    spectralPower G = G.energy := rfl

@[simp, grind =]
theorem spectralPower_eq_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    spectralPower G = G.energy := rfl

/-- When `posSpectrum G` is nonempty, `lambdaPlus G ∈ posSpectrum G`. -/
theorem lambdaPlus_mem_posSpectrum {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : (posSpectrum G).Nonempty) : lambdaPlus G ∈ posSpectrum G := by
  classical
  let s : Finset ℝ := (posSpectrum_finite G).toFinset
  have hs : s.Nonempty := (posSpectrum_finite G).toFinset_nonempty.mpr h
  have hmem : s.min' hs ∈ posSpectrum G :=
    (posSpectrum_finite G).mem_toFinset.mp (s.min'_mem hs)
  have heq : lambdaPlus G = s.min' hs := le_antisymm
    (csInf_le (posSpectrum_bddBelow G) hmem)
    (le_csInf h fun y hy ↦ s.min'_le y ((posSpectrum_finite G).mem_toFinset.mpr hy))
  rwa [heq]

/-- When `negSpectrum G` is nonempty, `lambdaMinus G ∈ negSpectrum G`. -/
theorem lambdaMinus_mem_negSpectrum {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : (negSpectrum G).Nonempty) : lambdaMinus G ∈ negSpectrum G := by
  classical
  let s : Finset ℝ := (negSpectrum_finite G).toFinset
  have hs : s.Nonempty := (negSpectrum_finite G).toFinset_nonempty.mpr h
  have hmem : s.max' hs ∈ negSpectrum G :=
    (negSpectrum_finite G).mem_toFinset.mp (s.max'_mem hs)
  have heq : lambdaMinus G = s.max' hs := le_antisymm
    (csSup_le h fun y hy ↦ s.le_max' y ((negSpectrum_finite G).mem_toFinset.mpr hy))
    (le_csSup (negSpectrum_bddAbove G) hmem)
  rwa [heq]

/-- When `posSpectrum G` is nonempty, `0 < lambdaPlus G`. -/
theorem lambdaPlus_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : (posSpectrum G).Nonempty) : 0 < lambdaPlus G := by
  obtain ⟨_, -, hi⟩ := (mem_posSpectrum_iff G _).mp (lambdaPlus_mem_posSpectrum h)
  exact hi

/-- When `negSpectrum G` is nonempty, `lambdaMinus G < 0`. -/
theorem lambdaMinus_neg {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : (negSpectrum G).Nonempty) : lambdaMinus G < 0 := by
  obtain ⟨_, -, hi⟩ := (mem_negSpectrum_iff G _).mp (lambdaMinus_mem_negSpectrum h)
  exact hi

/-- Every positive adjacency eigenvalue is at least `lambdaPlus G`. -/
theorem lambdaPlus_le_of_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    {i : Fin (Fintype.card V)} (hi : 0 < G.adjEigenvalues i) :
    lambdaPlus G ≤ G.adjEigenvalues i :=
  csInf_le (posSpectrum_bddBelow G) ⟨i, rfl, hi⟩

/-- Every negative adjacency eigenvalue is at most `lambdaMinus G`. -/
theorem le_lambdaMinus_of_neg {G : SimpleGraph V} [DecidableRel G.Adj]
    {i : Fin (Fintype.card V)} (hi : G.adjEigenvalues i < 0) :
    G.adjEigenvalues i ≤ lambdaMinus G :=
  le_csSup (negSpectrum_bddAbove G) ⟨i, rfl, hi⟩

/-- Characterization of `c ≤ lambdaPlus G` when `posSpectrum G` is nonempty. -/
theorem le_lambdaPlus_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : (posSpectrum G).Nonempty) {c : ℝ} :
    c ≤ lambdaPlus G ↔
      ∀ i : Fin (Fintype.card V), 0 < G.adjEigenvalues i → c ≤ G.adjEigenvalues i :=
  ⟨fun hle _ hi ↦ hle.trans (lambdaPlus_le_of_pos hi), fun hall ↦ le_csInf h fun r hr ↦ by
    rw [mem_posSpectrum_iff] at hr
    rcases hr with ⟨i, rfl, hi⟩
    exact hall i hi⟩

/-- Characterization of `lambdaMinus G ≤ c` when `negSpectrum G` is nonempty. -/
theorem lambdaMinus_le_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : (negSpectrum G).Nonempty) {c : ℝ} :
    lambdaMinus G ≤ c ↔
      ∀ i : Fin (Fintype.card V), G.adjEigenvalues i < 0 → G.adjEigenvalues i ≤ c :=
  ⟨fun hle _ hi ↦ (le_lambdaMinus_of_neg hi).trans hle, fun hall ↦ csSup_le h fun r hr ↦ by
    rw [mem_negSpectrum_iff] at hr
    rcases hr with ⟨i, rfl, hi⟩
    exact hall i hi⟩

/-- Equality criterion for `lambdaPlus G = x`. -/
theorem lambdaPlus_eq_of_mem_of_le {G : SimpleGraph V} [DecidableRel G.Adj] {x : ℝ}
    (hx_mem : ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = x) (hx_pos : 0 < x)
    (hx_min : ∀ i : Fin (Fintype.card V), 0 < G.adjEigenvalues i → x ≤ G.adjEigenvalues i) :
    lambdaPlus G = x := by
  rcases hx_mem with ⟨i₀, rfl⟩
  have hne : (posSpectrum G).Nonempty := ⟨G.adjEigenvalues i₀, i₀, rfl, hx_pos⟩
  exact le_antisymm (lambdaPlus_le_of_pos hx_pos) ((le_lambdaPlus_iff hne).mpr hx_min)

/-- Equality criterion for `lambdaMinus G = x`. -/
theorem lambdaMinus_eq_of_mem_of_ge {G : SimpleGraph V} [DecidableRel G.Adj] {x : ℝ}
    (hx_mem : ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = x) (hx_neg : x < 0)
    (hx_max : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i < 0 → G.adjEigenvalues i ≤ x) :
    lambdaMinus G = x := by
  rcases hx_mem with ⟨i₀, rfl⟩
  have hne : (negSpectrum G).Nonempty := ⟨G.adjEigenvalues i₀, i₀, rfl, hx_neg⟩
  exact le_antisymm ((lambdaMinus_le_iff hne).mpr hx_max) (le_lambdaMinus_of_neg hx_neg)

/-- `lambdaPlus G` is attained at some eigenvalue index when `posSpectrum G` is nonempty. -/
theorem exists_adjEigenvalues_eq_lambdaPlus {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : (posSpectrum G).Nonempty) :
    ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = lambdaPlus G := by
  obtain ⟨i, hi, -⟩ := (mem_posSpectrum_iff G _).mp (lambdaPlus_mem_posSpectrum h)
  exact ⟨i, hi⟩

/-- `lambdaMinus G` is attained at some eigenvalue index when `negSpectrum G` is nonempty. -/
theorem exists_adjEigenvalues_eq_lambdaMinus {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : (negSpectrum G).Nonempty) :
    ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = lambdaMinus G := by
  obtain ⟨i, hi, -⟩ := (mem_negSpectrum_iff G _).mp (lambdaMinus_mem_negSpectrum h)
  exact ⟨i, hi⟩

/-- For nonempty `posSpectrum G` and `negSpectrum G`, `spectralGap G = lambdaPlus G - lambdaMinus G`
is strictly positive and equals `|lambdaPlus G| + |lambdaMinus G|`. -/
theorem spectralGap_eq_abs_add_abs {G : SimpleGraph V} [DecidableRel G.Adj]
    (hp : (posSpectrum G).Nonempty) (hn : (negSpectrum G).Nonempty) :
    spectralGap G = |lambdaPlus G| + |lambdaMinus G| := by
  rw [spectralGap_def, abs_of_pos (lambdaPlus_pos hp), abs_of_neg (lambdaMinus_neg hn),
    sub_eq_add_neg]

/-- Upper bound `spectralGap G ≤ upper - lower` from bounds on positive and negative eigenvalues.
-/
theorem spectralGap_le_of_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    {upper lower : ℝ} (hu : lambdaPlus G ≤ upper) (hl : lower ≤ lambdaMinus G) :
    spectralGap G ≤ upper - lower := by
  rw [spectralGap_def]
  linarith

/-- Upper bound `spectralIndex G ≤ max upper (-lower)` from bounds on `lambdaPlus` and
`lambdaMinus`. -/
theorem spectralIndex_le_of_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    (hp : (posSpectrum G).Nonempty) (hn : (negSpectrum G).Nonempty) {upper lower : ℝ}
    (hu : lambdaPlus G ≤ upper) (hl : lower ≤ lambdaMinus G) :
    spectralIndex G ≤ max upper (-lower) := by
  rw [spectralIndex_def, abs_of_pos (lambdaPlus_pos hp), abs_of_neg (lambdaMinus_neg hn)]
  exact max_le_max hu (neg_le_neg hl)

/-- `spectralGap G` is positive when `posSpectrum G` and `negSpectrum G` are nonempty. -/
theorem spectralGap_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hp : (posSpectrum G).Nonempty) (hn : (negSpectrum G).Nonempty) :
    0 < spectralGap G := by
  rw [spectralGap_def]
  linarith [lambdaPlus_pos hp, lambdaMinus_neg hn]

/-- `spectralIndex G` is nonnegative unconditionally. -/
theorem spectralIndex_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ spectralIndex G :=
  le_max_of_le_left (abs_nonneg _)

/-- `spectralPower G` is nonnegative unconditionally. -/
theorem spectralPower_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ spectralPower G :=
  G.energy_nonneg

/-- Expression of `spectralPower G` as twice the sum of strictly positive eigenvalues. -/
theorem spectralPower_eq_two_mul_sum_pos (G : SimpleGraph V) [DecidableRel G.Adj] :
    spectralPower G =
      2 * ∑ i : Fin (Fintype.card V), if 0 < G.adjEigenvalues i then G.adjEigenvalues i else 0 := by
  classical
  have hzero := G.sum_adjEigenvalues_eq_zero
  have hsplit : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i =
      (∑ i : Fin (Fintype.card V), if 0 < G.adjEigenvalues i then G.adjEigenvalues i else 0) +
      (∑ i : Fin (Fintype.card V), if G.adjEigenvalues i < 0 then G.adjEigenvalues i else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (G.adjEigenvalues i) 0 with hneg | hz | hpos
    · simp [hneg, not_lt.mpr hneg.le]
    · simp [hz]
    · simp [hpos, not_lt.mpr hpos.le]
  have habs : G.energy =
      (∑ i : Fin (Fintype.card V), if 0 < G.adjEigenvalues i then G.adjEigenvalues i else 0) -
      (∑ i : Fin (Fintype.card V), if G.adjEigenvalues i < 0 then G.adjEigenvalues i else 0) := by
    rw [SimpleGraph.energy_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (G.adjEigenvalues i) 0 with hneg | hz | hpos
    · simp [abs_of_neg hneg, hneg, not_lt.mpr hneg.le]
    · simp [hz]
    · simp [abs_of_pos hpos, hpos, not_lt.mpr hpos.le]
  rw [spectralPower_def, habs]
  linarith

/-- Expression of `spectralPower G` as twice the sum of negated strictly negative eigenvalues. -/
theorem spectralPower_eq_two_mul_sum_neg (G : SimpleGraph V) [DecidableRel G.Adj] :
    spectralPower G =
      2 * ∑ i : Fin (Fintype.card V),
        if G.adjEigenvalues i < 0 then -G.adjEigenvalues i else 0 := by
  have hpos := spectralPower_eq_two_mul_sum_pos G
  have hzero := G.sum_adjEigenvalues_eq_zero
  have hsplit : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i =
      (∑ i : Fin (Fintype.card V), if 0 < G.adjEigenvalues i then G.adjEigenvalues i else 0) -
      (∑ i : Fin (Fintype.card V),
        if G.adjEigenvalues i < 0 then -G.adjEigenvalues i else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (G.adjEigenvalues i) 0 with hneg | hz | hpos'
    · simp [hneg, not_lt.mpr hneg.le]
    · simp [hz]
    · simp [hpos', not_lt.mpr hpos'.le]
  linarith

/-- Section 1 identity (`paper-clean.tex:83`): `Λ^{pow}(G) = ∑_{λ ∈ σ₊} λ - ∑_{λ ∈ σ₋} λ`
(summed with spectral multiplicity over indices). -/
theorem spectralPower_eq_sum_pos_sub_sum_neg (G : SimpleGraph V) [DecidableRel G.Adj] :
    spectralPower G =
      (∑ i : Fin (Fintype.card V), if 0 < G.adjEigenvalues i then G.adjEigenvalues i else 0) -
        ∑ i : Fin (Fintype.card V), if G.adjEigenvalues i < 0 then G.adjEigenvalues i else 0 := by
  have h2 := spectralPower_eq_two_mul_sum_neg G
  have h1 := spectralPower_eq_two_mul_sum_pos G
  have hneg : ∑ i : Fin (Fintype.card V),
      (if G.adjEigenvalues i < 0 then -G.adjEigenvalues i else 0) =
      - ∑ i : Fin (Fintype.card V),
        if G.adjEigenvalues i < 0 then G.adjEigenvalues i else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  linarith

/-- Graph isomorphisms preserve `posSpectrum`. -/
theorem iso_posSpectrum_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : posSpectrum G = posSpectrum H := by
  ext r
  simp only [mem_posSpectrum_iff, e.adjEigenvalues_eq, Function.comp_apply]
  exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨finCongr (Fintype.card_congr e.toEquiv) i, h1, h2⟩,
    fun ⟨j, h1, h2⟩ ↦ ⟨(finCongr (Fintype.card_congr e.toEquiv)).symm j,
      by simpa using h1, h2⟩⟩

/-- Graph isomorphisms preserve `negSpectrum`. -/
theorem iso_negSpectrum_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : negSpectrum G = negSpectrum H := by
  ext r
  simp only [mem_negSpectrum_iff, e.adjEigenvalues_eq, Function.comp_apply]
  exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨finCongr (Fintype.card_congr e.toEquiv) i, h1, h2⟩,
    fun ⟨j, h1, h2⟩ ↦ ⟨(finCongr (Fintype.card_congr e.toEquiv)).symm j,
      by simpa using h1, h2⟩⟩

/-- Graph isomorphisms preserve `lambdaPlus`. -/
theorem iso_lambdaPlus_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : lambdaPlus G = lambdaPlus H := by
  rw [lambdaPlus_def, lambdaPlus_def, iso_posSpectrum_eq e]

/-- Graph isomorphisms preserve `lambdaMinus`. -/
theorem iso_lambdaMinus_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : lambdaMinus G = lambdaMinus H := by
  rw [lambdaMinus_def, lambdaMinus_def, iso_negSpectrum_eq e]

/-- Graph isomorphisms preserve `spectralGap`. -/
theorem iso_spectralGap_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : spectralGap G = spectralGap H := by
  rw [spectralGap_def, spectralGap_def, iso_lambdaPlus_eq e, iso_lambdaMinus_eq e]

/-- Graph isomorphisms preserve `spectralIndex`. -/
theorem iso_spectralIndex_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : spectralIndex G = spectralIndex H := by
  rw [spectralIndex_def, spectralIndex_def, iso_lambdaPlus_eq e, iso_lambdaMinus_eq e]

/-- Graph isomorphisms preserve `spectralPower`. -/
theorem iso_spectralPower_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : spectralPower G = spectralPower H :=
  e.energy_eq

end SpectralIndices

/-! ### 2. Perturbed and Extremal Graph Constructions -/

section GraphConstructions

/-- The graph `K_{m,m}^{+e}` (`paper-clean.tex:319`) on `Fin 2 × Fin m`, obtained from the complete
bipartite graph `completeEquipartiteGraph 2 m` by adding the single edge between `(0, 0)` and
`(0, 1)` inside the first part. (For `m ≤ 1`, `(0, 0) = (0, 1)` so this coincides with
`completeEquipartiteGraph 2 m`.) -/
def completeBipartitePlusEdge (m : ℕ) : SimpleGraph (Fin 2 × Fin m) where
  Adj u v :=
    u.1 ≠ v.1 ∨
      (u.1.val = 0 ∧ v.1.val = 0 ∧
        ((u.2.val = 0 ∧ v.2.val = 1) ∨ (u.2.val = 1 ∧ v.2.val = 0)))
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
    fun ⟨h0, h1, h2⟩ ↦ Or.inr ⟨h1, h0, h2.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩)
      fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (fun hne ↦ hne rfl)
    fun ⟨_, _, h2⟩ ↦ h2.elim (fun ⟨a, b⟩ ↦ by omega) fun ⟨a, b⟩ ↦ by omega⟩

@[simp, grind =]
lemma completeBipartitePlusEdge_adj (m : ℕ) {u v : Fin 2 × Fin m} :
    (completeBipartitePlusEdge m).Adj u v ↔
      u.1 ≠ v.1 ∨
        (u.1.val = 0 ∧ v.1.val = 0 ∧
          ((u.2.val = 0 ∧ v.2.val = 1) ∨ (u.2.val = 1 ∧ v.2.val = 0))) :=
  Iff.rfl

/-- Decidable adjacency instance for `completeBipartitePlusEdge`. -/
instance instDecidableRelCompleteBipartitePlusEdgeAdj (m : ℕ) :
    DecidableRel (completeBipartitePlusEdge m).Adj :=
  fun u v ↦
    inferInstanceAs (Decidable (u.1 ≠ v.1 ∨
      (u.1.val = 0 ∧ v.1.val = 0 ∧
        ((u.2.val = 0 ∧ v.2.val = 1) ∨ (u.2.val = 1 ∧ v.2.val = 0)))))

/-- `completeEquipartiteGraph 2 m` is a spanning subgraph of `completeBipartitePlusEdge m`. -/
theorem completeEquipartiteGraph_le_completeBipartitePlusEdge (m : ℕ) :
    SimpleGraph.completeEquipartiteGraph 2 m ≤ completeBipartitePlusEdge m :=
  fun _ _ h ↦ Or.inl h

/-- For `2 ≤ m`, `completeBipartitePlusEdge m` equals joining edge `s((0, 0), (0, 1))` to
`completeEquipartiteGraph 2 m`. -/
theorem completeBipartitePlusEdge_eq_sup {m : ℕ} (hm : 2 ≤ m) :
    completeBipartitePlusEdge m =
      SimpleGraph.completeEquipartiteGraph 2 m ⊔
        SimpleGraph.fromEdgeSet
          {s((0, (⟨0, by omega⟩ : Fin m)), (0, (⟨1, by omega⟩ : Fin m)))} := by
  ext u v
  simp only [completeBipartitePlusEdge_adj, SimpleGraph.sup_adj,
    SimpleGraph.completeEquipartiteGraph_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff, ne_eq]
  constructor
  · rintro (h | ⟨hu1, hv1, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩)
    · exact Or.inl h
    · refine Or.inr ⟨Or.inl ⟨⟨hu1, h0⟩, ⟨hv1, h1⟩⟩, ?_⟩
      rintro ⟨-, h01⟩; omega
    · refine Or.inr ⟨Or.inr ⟨⟨hu1, h0⟩, ⟨hv1, h1⟩⟩, ?_⟩
      rintro ⟨-, h01⟩; omega
  · rintro (h | ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ | ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, _⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hu1, hv1, Or.inl ⟨hu2, hv2⟩⟩
    · exact Or.inr ⟨hu1, hv1, Or.inr ⟨hu2, hv2⟩⟩

/-- For `1 ≤ m`, `completeBipartitePlusEdge m` is connected. -/
theorem connected_completeBipartitePlusEdge {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartitePlusEdge m).Connected := by
  have : Nonempty (Fin 2 × Fin m) := ⟨(0, ⟨0, hm⟩)⟩
  refine ⟨fun u v ↦ ?_⟩
  rcases u with ⟨ui, uj⟩
  rcases v with ⟨vi, vj⟩
  fin_cases ui <;> fin_cases vi
  · exact SimpleGraph.Reachable.trans
      (SimpleGraph.Adj.reachable (by simp : (completeBipartitePlusEdge m).Adj (0, uj) (1, ⟨0, hm⟩)))
      (SimpleGraph.Adj.reachable (by simp : (completeBipartitePlusEdge m).Adj (1, ⟨0, hm⟩) (0, vj)))
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact SimpleGraph.Reachable.trans
      (SimpleGraph.Adj.reachable (by simp : (completeBipartitePlusEdge m).Adj (1, uj) (0, ⟨0, hm⟩)))
      (SimpleGraph.Adj.reachable (by simp : (completeBipartitePlusEdge m).Adj (0, ⟨0, hm⟩) (1, vj)))

/-- For `2 ≤ m`, `completeBipartitePlusEdge m` is non-bipartite (contains a triangle). -/
theorem not_isBipartite_completeBipartitePlusEdge {m : ℕ} (hm : 2 ≤ m) :
    ¬ (completeBipartitePlusEdge m).IsBipartite := by
  intro ⟨c⟩
  let v0 : Fin 2 × Fin m := (0, ⟨0, by omega⟩)
  let v1 : Fin 2 × Fin m := (0, ⟨1, by omega⟩)
  let v2 : Fin 2 × Fin m := (1, ⟨0, by omega⟩)
  have ha01 : (completeBipartitePlusEdge m).Adj v0 v1 := by simp [v0, v1]
  have ha02 : (completeBipartitePlusEdge m).Adj v0 v2 := by simp [v0, v2]
  have ha12 : (completeBipartitePlusEdge m).Adj v1 v2 := by simp [v1, v2]
  have h1 := c.valid ha01
  have h2 := c.valid ha02
  have h3 := c.valid ha12
  have htri : ∀ a b d : Fin 2, a ≠ b → a ≠ d → b ≠ d → False := by decide
  exact htri (c v0) (c v1) (c v2) h1 h2 h3

/-- The noncomplete graph `K_a ∨ (K_2 ⊔ K_2)` on `Fin a ⊕ (Fin 2 ⊕ Fin 2)` (`a + 4` vertices).
For `a = 3` (`7` vertices), this is the second maximizing graph for `Λ^{pow} = 12` depicted in
`fig-graf-maxLambdaPower-2-second`; for `a ≥ 4` (`m ≥ 8`), it gives a connected noncomplete graph
with `spectralPower > 2 * (m - 1)`. -/
def joinCliqueDisjointK2 (a : ℕ) : SimpleGraph (Fin a ⊕ (Fin 2 ⊕ Fin 2)) :=
  (⊤ : SimpleGraph (Fin a)).join
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)))

/-- Decidable adjacency instance for `joinCliqueDisjointK2`. -/
instance instDecidableRelJoinCliqueDisjointK2Adj (a : ℕ) :
    DecidableRel (joinCliqueDisjointK2 a).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (x ≠ y))
  | .inr (.inl x), .inr (.inl y) => inferInstanceAs (Decidable (x ≠ y))
  | .inr (.inr x), .inr (.inr y) => inferInstanceAs (Decidable (x ≠ y))
  | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) =>
      isFalse (by simp [joinCliqueDisjointK2])
  | .inl _, .inr _ | .inr _, .inl _ => isTrue (by simp [joinCliqueDisjointK2])

@[simp, grind =]
theorem joinCliqueDisjointK2_adj (a : ℕ) {u v : Fin a ⊕ (Fin 2 ⊕ Fin 2)} :
    (joinCliqueDisjointK2 a).Adj u v ↔
      ((⊤ : SimpleGraph (Fin a)).join
        ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)))).Adj u v :=
  Iff.rfl

/-- `joinCliqueDisjointK2 a` is connected whenever `1 ≤ a`. -/
theorem connected_joinCliqueDisjointK2 {a : ℕ} (ha : 1 ≤ a) :
    (joinCliqueDisjointK2 a).Connected := by
  have : Nonempty (Fin a ⊕ (Fin 2 ⊕ Fin 2)) := ⟨Sum.inl ⟨0, ha⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  let hub : Fin a ⊕ (Fin 2 ⊕ Fin 2) := Sum.inl ⟨0, ha⟩
  have hreach : ∀ x : Fin a ⊕ (Fin 2 ⊕ Fin 2), (joinCliqueDisjointK2 a).Reachable hub x := by
    rintro (x | y)
    · by_cases hx : x = ⟨0, ha⟩
      · subst hx; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [hub, joinCliqueDisjointK2, Ne.symm hx])
    · exact SimpleGraph.Adj.reachable (by simp [hub, joinCliqueDisjointK2])
  exact (hreach u).symm.trans (hreach v)

/-- `joinCliqueDisjointK2 a` is not complete (the two `K_2` components are nonadjacent). -/
theorem joinCliqueDisjointK2_ne_top (a : ℕ) :
    joinCliqueDisjointK2 a ≠ ⊤ := by
  intro h
  have h1 : ¬ (joinCliqueDisjointK2 a).Adj (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) := by
    simp [joinCliqueDisjointK2]
  have h2 : (⊤ : SimpleGraph (Fin a ⊕ (Fin 2 ⊕ Fin 2))).Adj
      (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) := by
    simp
  exact h1 (h ▸ h2)

/-- Adding one universal vertex to `G` (`G ∨ K_1`, `paper-clean.tex:383-386`). -/
def addUniversalVertex {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ Fin 1) :=
  G.join (⊥ : SimpleGraph (Fin 1))

@[simp, grind =]
theorem addUniversalVertex_adj {V : Type*} (G : SimpleGraph V) {u v : V ⊕ Fin 1} :
    (addUniversalVertex G).Adj u v ↔
      (G.join (⊥ : SimpleGraph (Fin 1))).Adj u v :=
  Iff.rfl

/-- Decidable adjacency instance for `addUniversalVertex`. -/
instance instDecidableRelAddUniversalVertexAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (addUniversalVertex G).Adj :=
  inferInstanceAs (DecidableRel (G.join (⊥ : SimpleGraph (Fin 1))).Adj)

/-- Adding one pendant vertex connected solely to `i₀ : V` (`paper-clean.tex:387-390`). -/
def addPendantVertex {V : Type*} (G : SimpleGraph V) (i₀ : V) : SimpleGraph (V ⊕ Fin 1) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr _ => x = i₀
    | Sum.inr _, Sum.inl y => y = i₀
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with x | _ <;> rcases v with y | _
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with x | _
    · exact G.loopless.irrefl x h
    · exact h⟩

@[simp, grind =]
theorem addPendantVertex_adj {V : Type*} (G : SimpleGraph V) (i₀ : V) {u v : V ⊕ Fin 1} :
    (addPendantVertex G i₀).Adj u v ↔
      match u, v with
      | Sum.inl x, Sum.inl y => G.Adj x y
      | Sum.inl x, Sum.inr _ => x = i₀
      | Sum.inr _, Sum.inl y => y = i₀
      | Sum.inr _, Sum.inr _ => False :=
  Iff.rfl

/-- Decidable adjacency instance for `addPendantVertex`. -/
instance instDecidableRelAddPendantVertexAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i₀ : V) :
    DecidableRel (addPendantVertex G i₀).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (G.Adj x y))
  | .inl x, .inr _ => inferInstanceAs (Decidable (x = i₀))
  | .inr _, .inl y => inferInstanceAs (Decidable (y = i₀))
  | .inr _, .inr _ => isFalse id

end GraphConstructions

end Papers.arxiv_2306_06860
