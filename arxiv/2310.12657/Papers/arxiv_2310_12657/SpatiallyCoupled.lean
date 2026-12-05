module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeinab Roostaie, Mohammad Gholami, Farzad
   Parvaresh, "4-Cycle Free Spatially Coupled LDPC Codes with an Explicit Construction",
   arXiv:2310.12657 (v1), https://arxiv.org/abs/2310.12657. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Real.Lemmas
public import PaperLib.InformationTheory.Coding.TannerGraph.FourCycleFree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatially Coupled LDPC Parity-Check Matrices and Incidence Construction

This module formalizes Section 2 and the first half of Section 3 of Roostaie, Gholami, and
Parvaresh (`arXiv:2310.12657v1`):

1. Unterminated and terminated spatially coupled LDPC (SC-LDPC) parity-check matrices
   $\mathcal{H}(B_0, \dots, B_w)$ and $\mathcal{H}^{(L)}(B_0, \dots, B_w)$, constraint length
   $\nu = p(w + 1)$, terminated design rate $R^{(L)} = 1 - \frac{(L + w)p}{Lq}$, and its
   asymptotic limit $R^\infty = 1 - \frac{p}{q}$.
2. The set of all elements (SOE) $\mathcal{E}$ and binary incidence matrices $\mathcal{M}_e$ of
   a non-negative integer matrix $E \in \mathbb{N}^{p \times q}$, together with the $4$-cycle
   freeness condition $E_{i_2, j_1} - E_{i_1, j_1} \neq E_{i_2, j_2} - E_{i_1, j_2}$.
3. **Theorem 1 (`\ref{thm0}`)**: when $I = [i_0, i_0 + w]$ is a consecutive integer interval
   containing $\mathcal{E}$, the SC-LDPC parity-check matrix $\mathcal{H}(E)$ is $4$-cycle free
   (and its Tanner graph has extended girth at least $6$) if and only if $E$ is $4$-cycle free.
4. **Example 1 (`eq2`)**: verification of the $3 \times 4$ matrix $E$ with SOE entries in
   $[0, 5]$ and girth $\ge 6$ of its coupled Tanner graph.

## Main declarations

* `Papers.arxiv_2310_12657.scParityCheckMatrix`,
  `Papers.arxiv_2310_12657.terminatedSCParityCheckMatrix`,
  `Papers.arxiv_2310_12657.constraintLength`, `Papers.arxiv_2310_12657.terminatedCodeRate`,
  `Papers.arxiv_2310_12657.asymptoticCodeRate`,
  `Papers.arxiv_2310_12657.tendsto_terminatedCodeRate`.
* `Papers.arxiv_2310_12657.soe`, `Papers.arxiv_2310_12657.incidenceMatrix`,
  `Papers.arxiv_2310_12657.scParityCheckOfIndexSeq`,
  `Papers.arxiv_2310_12657.scParityCheckOfInterval`,
  `Papers.arxiv_2310_12657.terminatedSCParityCheckOfInterval`.
* `Papers.arxiv_2310_12657.IsFourCycleFreeMatrix`,
  `Papers.arxiv_2310_12657.scParityCheckOfInterval_isTannerFourCycleFree_iff`,
  `Papers.arxiv_2310_12657.scParityCheckOfInterval_six_le_egirth_iff`,
  `Papers.arxiv_2310_12657.terminatedSCParityCheckOfInterval_isTannerFourCycleFree`.
* `Papers.arxiv_2310_12657.example1Matrix`,
  `Papers.arxiv_2310_12657.isFourCycleFreeMatrix_example1Matrix`.

## Source correspondence

Anchored to `paper_of_Spatially_Coupled,_12-12-2022.tex`
(`arXiv:2310.12657v1`):

* Section 2 (`\label{eq0}`, lines 123–155): `scParityCheckMatrix`,
  `terminatedSCParityCheckMatrix`, `constraintLength`, `terminatedCodeRate`,
  `asymptoticCodeRate`, `tendsto_terminatedCodeRate`.
* Section 3 (`\label{eq2}`, lines 180–226): `soe`, `incidenceMatrix`,
  `scParityCheckOfIndexSeq`, `scParityCheckOfInterval`, `terminatedSCParityCheckOfInterval`.
* Section 3 Definition 1 (lines 201–204): `IsFourCycleFreeMatrix`.
* Section 3 Theorem 1 (`\label{thm0}`, lines 228–244):
  `scParityCheckOfInterval_isTannerFourCycleFree_iff`,
  `scParityCheckOfInterval_six_le_egirth_iff`,
  `terminatedSCParityCheckOfInterval_isTannerFourCycleFree`.
* Section 3 Example 1 (lines 245–279): `example1Matrix`, `isFourCycleFreeMatrix_example1Matrix`.

## Formalization Notes

* Definition 1 (`paper_of_Spatially_Coupled,_12-12-2022.tex:201-204`) prints
  $e_{i_2,j_1} - e_{i_1,j_1} \neq e_{i_1,j_2} - e_{i_2,j_2}$ with inverted right-hand signs;
  `IsFourCycleFreeMatrix` uses the standard condition
  $e_{i_2,j_1} - e_{i_1,j_1} \neq e_{i_2,j_2} - e_{i_1,j_2}$ matching line 234 and Theorem 1.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_12657

/-! ### Section 2: SC-LDPC Parity-Check Matrices, Constraint Length, and Rate -/

section SpatialCoupling

/-- The unterminated parity-check matrix $\mathcal{H}(B_0, \dots, B_w)$ of an SC-LDPC code
constructed from $w + 1$ component matrices $B_0, \dots, B_w \in \mathbb{N}^{p \times q}$.
Block $(t, s) \in \mathbb{N} \times \mathbb{N}$ equals $B_{t - s}$ when $s \le t \le s + w$,
and $0$ otherwise. -/
def scParityCheckMatrix {p q w : ℕ} (B : Fin (w + 1) → Matrix (Fin p) (Fin q) ℕ) :
    Matrix (ℕ × Fin p) (ℕ × Fin q) ℕ :=
  fun r c ↦
    if h : c.1 ≤ r.1 ∧ r.1 ≤ c.1 + w then
      B ⟨r.1 - c.1, by omega⟩ r.2 c.2
    else
      0

/-- Evaluation of `scParityCheckMatrix` inside the coupling band `s ≤ t ≤ s + w`. -/
@[simp]
theorem scParityCheckMatrix_apply_of_mem {p q w : ℕ}
    (B : Fin (w + 1) → Matrix (Fin p) (Fin q) ℕ) (t : ℕ) (i : Fin p) (s : ℕ) (j : Fin q)
    (h : s ≤ t ∧ t ≤ s + w) :
    scParityCheckMatrix B (t, i) (s, j) = B ⟨t - s, by omega⟩ i j := by
  simp [scParityCheckMatrix, h]

/-- Evaluation of `scParityCheckMatrix` outside the coupling band `s ≤ t ≤ s + w`. -/
@[simp]
theorem scParityCheckMatrix_apply_of_not_mem {p q w : ℕ}
    (B : Fin (w + 1) → Matrix (Fin p) (Fin q) ℕ) (t : ℕ) (i : Fin p) (s : ℕ) (j : Fin q)
    (h : ¬ (s ≤ t ∧ t ≤ s + w)) :
    scParityCheckMatrix B (t, i) (s, j) = 0 := by
  simp [scParityCheckMatrix, h]

/-- The terminated parity-check matrix $\mathcal{H}^{(L)}(B_0, \dots, B_w)$ of size
$(L + w)p \times Lq$ obtained by terminating $\mathcal{H}(B_0, \dots, B_w)$ after $L$ variable
time steps. -/
def terminatedSCParityCheckMatrix {p q w : ℕ} (L : ℕ)
    (B : Fin (w + 1) → Matrix (Fin p) (Fin q) ℕ) :
    Matrix (Fin (L + w) × Fin p) (Fin L × Fin q) ℕ :=
  fun r c ↦
    if h : c.1.1 ≤ r.1.1 ∧ r.1.1 ≤ c.1.1 + w then
      B ⟨r.1.1 - c.1.1, by omega⟩ r.2 c.2
    else
      0

/-- Evaluation of `terminatedSCParityCheckMatrix` inside the coupling band. -/
@[simp]
theorem terminatedSCParityCheckMatrix_apply_of_mem {p q w : ℕ} (L : ℕ)
    (B : Fin (w + 1) → Matrix (Fin p) (Fin q) ℕ) (t : Fin (L + w)) (i : Fin p)
    (s : Fin L) (j : Fin q) (h : s.1 ≤ t.1 ∧ t.1 ≤ s.1 + w) :
    terminatedSCParityCheckMatrix L B (t, i) (s, j) = B ⟨t.1 - s.1, by omega⟩ i j := by
  simp [terminatedSCParityCheckMatrix, h]

/-- Evaluation of `terminatedSCParityCheckMatrix` outside the coupling band. -/
@[simp]
theorem terminatedSCParityCheckMatrix_apply_of_not_mem {p q w : ℕ} (L : ℕ)
    (B : Fin (w + 1) → Matrix (Fin p) (Fin q) ℕ) (t : Fin (L + w)) (i : Fin p)
    (s : Fin L) (j : Fin q) (h : ¬ (s.1 ≤ t.1 ∧ t.1 ≤ s.1 + w)) :
    terminatedSCParityCheckMatrix L B (t, i) (s, j) = 0 := by
  simp [terminatedSCParityCheckMatrix, h]

/-- The terminated matrix `terminatedSCParityCheckMatrix L B` is the upper-left finite
submatrix of `scParityCheckMatrix B`. -/
theorem terminatedSCParityCheckMatrix_eq_submatrix {p q w : ℕ} (L : ℕ)
    (B : Fin (w + 1) → Matrix (Fin p) (Fin q) ℕ) :
    terminatedSCParityCheckMatrix L B =
      (scParityCheckMatrix B).submatrix (Prod.map Fin.val id) (Prod.map Fin.val id) := by
  ext ⟨t, i⟩ ⟨s, j⟩
  simp [terminatedSCParityCheckMatrix, scParityCheckMatrix]

/-- Constraint length $\nu = p(w + 1)$ of an SC-LDPC code with $p$ check nodes per copy and
coupling width $w$. -/
def constraintLength (p w : ℕ) : ℕ :=
  p * (w + 1)

/-- Design rate $R^{(L)} = 1 - \frac{(L + w)p}{Lq}$ of a terminated $(p, q)$ SC-LDPC code with
coupling width $w$ and coupling length $L$. -/
noncomputable def terminatedCodeRate (p q w L : ℕ) : ℝ :=
  1 - (((L + w) * p : ℕ) : ℝ) / (((L * q : ℕ) : ℝ))

/-- Asymptotic design rate $R^\infty = 1 - \frac{p}{q}$ as $L \to \infty$. -/
noncomputable def asymptoticCodeRate (p q : ℕ) : ℝ :=
  1 - (p : ℝ) / (q : ℝ)

/-- As $L \to \infty$ (with $q > 0$), the terminated design rate $R^{(L)}$ converges to
$R^\infty = 1 - \frac{p}{q}$. -/
theorem tendsto_terminatedCodeRate (p q w : ℕ) (hq : 0 < q) :
    Filter.Tendsto (terminatedCodeRate p q w) Filter.atTop (nhds (asymptoticCodeRate p q)) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hlim : Filter.Tendsto (fun L : ℕ ↦ (((L + w) * p : ℕ) : ℝ) / (((L * q : ℕ) : ℝ)))
      Filter.atTop (nhds ((p : ℝ) / (q : ℝ))) := by
    have h1 : Filter.Tendsto
        (fun L : ℕ ↦ (p : ℝ) / (q : ℝ) + ((w * p : ℕ) : ℝ) / ((L : ℝ) * (q : ℝ)))
        Filter.atTop (nhds ((p : ℝ) / (q : ℝ))) := by
      simpa using (tendsto_const_nhds (x := (p : ℝ) / (q : ℝ))).add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const
          (Nat.cast_pos.mpr hq)))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with L hL
    have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    push_cast
    field_simp [hLR, hqR]
  have hfun : terminatedCodeRate p q w =
      fun L : ℕ ↦ (1 : ℝ) - (((L + w) * p : ℕ) : ℝ) / (((L * q : ℕ) : ℝ)) := by
    funext L
    simp [terminatedCodeRate]
  rw [hfun, asymptoticCodeRate]
  exact (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

end SpatialCoupling

/-! ### Section 3: Set of All Elements, Incidence Matrices, and Theorem 1 -/

section IncidenceConstruction

/-- The set of all elements (SOE) $\mathcal{E} = \{e_{i,j} : 1 \le i \le p, 1 \le j \le q\}$
of a matrix $E \in \mathbb{N}^{p \times q}$. -/
def soe {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) : Finset ℕ :=
  Finset.univ.image fun rc : Fin p × Fin q ↦ E rc.1 rc.2

/-- Membership characterization for `soe E`. -/
@[simp]
theorem mem_soe_iff {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) (e : ℕ) :
    e ∈ soe E ↔ ∃ i j, E i j = e := by
  simp [soe]

/-- Every entry `E i j` belongs to `soe E`. -/
theorem entry_mem_soe {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) (i : Fin p) (j : Fin q) :
    E i j ∈ soe E :=
  (mem_soe_iff E (E i j)).mpr ⟨i, j, rfl⟩

/-- The binary incidence matrix $\mathcal{M}_e \in \mathbb{N}^{p \times q}$ of value
$e \in \mathbb{N}$ in matrix $E$, with $(i, j)$-th entry equal to $1$ if $E_{i, j} = e$ and $0$
otherwise. -/
def incidenceMatrix {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) (e : ℕ) :
    Matrix (Fin p) (Fin q) ℕ :=
  fun i j ↦ if E i j = e then 1 else 0

/-- Entrywise evaluation of `incidenceMatrix`. -/
@[simp]
theorem incidenceMatrix_apply {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) (e : ℕ)
    (i : Fin p) (j : Fin q) :
    incidenceMatrix E e i j = if E i j = e then 1 else 0 := by
  simp [incidenceMatrix]

/-- `incidenceMatrix E e i j ≠ 0` if and only if `E i j = e`. -/
theorem incidenceMatrix_ne_zero_iff {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) (e : ℕ)
    (i : Fin p) (j : Fin q) :
    incidenceMatrix E e i j ≠ 0 ↔ E i j = e := by
  simp [incidenceMatrix]

/-- If $e \notin \mathcal{E}$, then $\mathcal{M}_e$ is the zero matrix. -/
theorem incidenceMatrix_eq_zero_of_not_mem_soe {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) {e : ℕ}
    (he : e ∉ soe E) :
    incidenceMatrix E e = 0 := by
  ext i j
  have hne : E i j ≠ e := fun h ↦ he (h ▸ entry_mem_soe E i j)
  simp [incidenceMatrix, hne]

/-- When $\mathcal{E} \subseteq I$, the incidence matrices $\{\mathcal{M}_e : e \in I\}$ sum to
the all-ones $p \times q$ base matrix $B = \mathbf{1}_{p \times q}$. -/
theorem sum_incidenceMatrix_eq_allOnes {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) (I : Finset ℕ)
    (hI : soe E ⊆ I) :
    (∑ e ∈ I, incidenceMatrix E e) = fun _ _ ↦ 1 := by
  ext i j
  rw [Matrix.sum_apply]
  have hmem : E i j ∈ I := hI (entry_mem_soe E i j)
  simp [incidenceMatrix, hmem]

/-- The unterminated SC-LDPC parity-check matrix $\mathcal{H}(E) = \mathcal{H}(\mathcal{M}_{i_0},
\dots, \mathcal{M}_{i_w})$ associated to $E$ and an index sequence `idx : Fin (w + 1) → ℕ`. -/
def scParityCheckOfIndexSeq {p q w : ℕ} (E : Matrix (Fin p) (Fin q) ℕ)
    (idx : Fin (w + 1) → ℕ) :
    Matrix (ℕ × Fin p) (ℕ × Fin q) ℕ :=
  scParityCheckMatrix (fun k ↦ incidenceMatrix E (idx k))

/-- Entrywise evaluation of `scParityCheckOfIndexSeq`. -/
@[simp]
theorem scParityCheckOfIndexSeq_apply {p q w : ℕ} (E : Matrix (Fin p) (Fin q) ℕ)
    (idx : Fin (w + 1) → ℕ) (r : ℕ × Fin p) (c : ℕ × Fin q) :
    scParityCheckOfIndexSeq E idx r c =
      if h : c.1 ≤ r.1 ∧ r.1 ≤ c.1 + w then
        incidenceMatrix E (idx ⟨r.1 - c.1, by omega⟩) r.2 c.2
      else
        0 := by
  simp [scParityCheckOfIndexSeq, scParityCheckMatrix]

/-- The terminated SC-LDPC parity-check matrix $\mathcal{H}^{(L)}(E)$ associated to $E$ and
`idx : Fin (w + 1) → ℕ`. -/
def terminatedSCParityCheckOfIndexSeq {p q w : ℕ} (L : ℕ) (E : Matrix (Fin p) (Fin q) ℕ)
    (idx : Fin (w + 1) → ℕ) :
    Matrix (Fin (L + w) × Fin p) (Fin L × Fin q) ℕ :=
  terminatedSCParityCheckMatrix L (fun k ↦ incidenceMatrix E (idx k))

/-- Unterminated SC-LDPC parity-check matrix $\mathcal{H}(E)$ for a consecutive integer interval
$I = [i_0, i_0 + w]$. -/
def scParityCheckOfInterval {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) (i₀ w : ℕ) :
    Matrix (ℕ × Fin p) (ℕ × Fin q) ℕ :=
  scParityCheckOfIndexSeq E (fun k : Fin (w + 1) ↦ i₀ + k.1)

/-- Entrywise evaluation of `scParityCheckOfInterval`. -/
@[simp]
theorem scParityCheckOfInterval_apply {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) (i₀ w : ℕ)
    (r : ℕ × Fin p) (c : ℕ × Fin q) :
    scParityCheckOfInterval E i₀ w r c =
      if c.1 ≤ r.1 ∧ r.1 ≤ c.1 + w then
        incidenceMatrix E (i₀ + (r.1 - c.1)) r.2 c.2
      else
        0 := by
  rfl

/-- Terminated SC-LDPC parity-check matrix $\mathcal{H}^{(L)}(E)$ for a consecutive integer interval
$I = [i_0, i_0 + w]$. -/
def terminatedSCParityCheckOfInterval {p q : ℕ} (L : ℕ) (E : Matrix (Fin p) (Fin q) ℕ)
    (i₀ w : ℕ) :
    Matrix (Fin (L + w) × Fin p) (Fin L × Fin q) ℕ :=
  terminatedSCParityCheckOfIndexSeq L E (fun k : Fin (w + 1) ↦ i₀ + k.1)

/-- **Definition 1 (repaired)**: A matrix $E \in \mathbb{N}^{p \times q}$ is **$4$-cycle free** if
$E_{i_2, j_1} - E_{i_1, j_1} \neq E_{i_2, j_2} - E_{i_1, j_2}$ (in $\mathbb{Z}$) for every
$i_1 < i_2$ in `Fin p` and $j_1 < j_2$ in `Fin q`. -/
def IsFourCycleFreeMatrix {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∀ ⦃i₁ i₂ : Fin p⦄ ⦃j₁ j₂ : Fin q⦄,
    i₁ < i₂ → j₁ < j₂ →
      (E i₂ j₁ : ℤ) - (E i₁ j₁ : ℤ) ≠ (E i₂ j₂ : ℤ) - (E i₁ j₂ : ℤ)

/-- Definitional characterization of `IsFourCycleFreeMatrix`. -/
theorem isFourCycleFreeMatrix_iff {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) :
    IsFourCycleFreeMatrix E ↔
      ∀ ⦃i₁ i₂ : Fin p⦄ ⦃j₁ j₂ : Fin q⦄,
        i₁ < i₂ → j₁ < j₂ →
          (E i₂ j₁ : ℤ) - (E i₁ j₁ : ℤ) ≠ (E i₂ j₂ : ℤ) - (E i₁ j₂ : ℤ) := by
  rfl

/-- Symmetry-extended characterization of `IsFourCycleFreeMatrix` for any distinct row pair
`i₁ ≠ i₂` and column pair `j₁ ≠ j₂`. -/
theorem isFourCycleFreeMatrix_iff_ne {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℕ) :
    IsFourCycleFreeMatrix E ↔
      ∀ ⦃i₁ i₂ : Fin p⦄ ⦃j₁ j₂ : Fin q⦄,
        i₁ ≠ i₂ → j₁ ≠ j₂ →
          (E i₂ j₁ : ℤ) - (E i₁ j₁ : ℤ) ≠ (E i₂ j₂ : ℤ) - (E i₁ j₂ : ℤ) := by
  constructor
  · intro hE i₁ i₂ j₁ j₂ hi hj heq
    rcases lt_or_gt_of_ne hi with hi' | hi' <;> rcases lt_or_gt_of_ne hj with hj' | hj'
    · exact hE hi' hj' heq
    · exact hE hi' hj' heq.symm
    · exact hE hi' hj' (by omega)
    · exact hE hi' hj' (by omega)
  · intro h i₁ i₂ j₁ j₂ hi hj
    exact h hi.ne hj.ne

/-- **Theorem 1 (`\ref{thm0}`)**: When $I = [i_0, i_0 + w]$ is a consecutive integer interval
containing $\mathcal{E} = \mathrm{soe}(E)$, the SC-LDPC parity-check matrix $\mathcal{H}(E)$ is
Tanner $4$-cycle free if and only if $E$ is $4$-cycle free. -/
theorem scParityCheckOfInterval_isTannerFourCycleFree_iff {p q : ℕ}
    (E : Matrix (Fin p) (Fin q) ℕ) (i₀ w : ℕ)
    (hI : ∀ i j, i₀ ≤ E i j ∧ E i j ≤ i₀ + w) :
    PaperLib.Matrix.IsTannerFourCycleFree (scParityCheckOfInterval E i₀ w) ↔
      IsFourCycleFreeMatrix E := by
  rw [isFourCycleFreeMatrix_iff_ne, PaperLib.Matrix.isTannerFourCycleFree_iff]
  constructor
  · intro hH i₁ i₂ j₁ j₂ hi hj heq
    obtain ⟨hlo11, hhi11⟩ := hI i₁ j₁
    obtain ⟨hlo12, hhi12⟩ := hI i₁ j₂
    obtain ⟨hlo21, hhi21⟩ := hI i₂ j₁
    obtain ⟨hlo22, hhi22⟩ := hI i₂ j₂
    let s₁ : ℕ := E i₁ j₂ - i₀
    let s₂ : ℕ := E i₁ j₁ - i₀
    let t₁ : ℕ := s₁ + s₂
    let t₂ : ℕ := t₁ + E i₂ j₁ - E i₁ j₁
    have ht1_1 : s₁ ≤ t₁ ∧ t₁ ≤ s₁ + w := by omega
    have ht1_2 : s₂ ≤ t₁ ∧ t₁ ≤ s₂ + w := by omega
    have ht2_1 : s₁ ≤ t₂ ∧ t₂ ≤ s₁ + w := by omega
    have ht2_2 : s₂ ≤ t₂ ∧ t₂ ≤ s₂ + w := by omega
    have hr : (t₁, i₁) ≠ (t₂, i₂) := fun h ↦ hi (Prod.mk.inj h).2
    have hc : (s₁, j₁) ≠ (s₂, j₂) := fun h ↦ hj (Prod.mk.inj h).2
    have h11 : scParityCheckOfInterval E i₀ w (t₁, i₁) (s₁, j₁) ≠ 0 := by
      simp only [scParityCheckOfInterval, scParityCheckOfIndexSeq,
        scParityCheckMatrix_apply_of_mem _ _ _ _ _ ht1_1, incidenceMatrix_ne_zero_iff]
      omega
    have h12 : scParityCheckOfInterval E i₀ w (t₁, i₁) (s₂, j₂) ≠ 0 := by
      simp only [scParityCheckOfInterval, scParityCheckOfIndexSeq,
        scParityCheckMatrix_apply_of_mem _ _ _ _ _ ht1_2, incidenceMatrix_ne_zero_iff]
      omega
    have h21 : scParityCheckOfInterval E i₀ w (t₂, i₂) (s₁, j₁) ≠ 0 := by
      simp only [scParityCheckOfInterval, scParityCheckOfIndexSeq,
        scParityCheckMatrix_apply_of_mem _ _ _ _ _ ht2_1, incidenceMatrix_ne_zero_iff]
      omega
    have h22 : scParityCheckOfInterval E i₀ w (t₂, i₂) (s₂, j₂) ≠ 0 := by
      simp only [scParityCheckOfInterval, scParityCheckOfIndexSeq,
        scParityCheckMatrix_apply_of_mem _ _ _ _ _ ht2_2, incidenceMatrix_ne_zero_iff]
      omega
    exact hH hr hc h11 h12 h21 h22
  · intro hE
    rintro ⟨t₁, i₁⟩ ⟨t₂, i₂⟩ ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ hr hc h11 h12 h21 h22
    have hb11 : s₁ ≤ t₁ ∧ t₁ ≤ s₁ + w := by
      by_contra h
      simp [scParityCheckOfInterval, scParityCheckOfIndexSeq, h] at h11
    have hb12 : s₂ ≤ t₁ ∧ t₁ ≤ s₂ + w := by
      by_contra h
      simp [scParityCheckOfInterval, scParityCheckOfIndexSeq, h] at h12
    have hb21 : s₁ ≤ t₂ ∧ t₂ ≤ s₁ + w := by
      by_contra h
      simp [scParityCheckOfInterval, scParityCheckOfIndexSeq, h] at h21
    have hb22 : s₂ ≤ t₂ ∧ t₂ ≤ s₂ + w := by
      by_contra h
      simp [scParityCheckOfInterval, scParityCheckOfIndexSeq, h] at h22
    simp only [scParityCheckOfInterval, scParityCheckOfIndexSeq,
      scParityCheckMatrix_apply_of_mem _ _ _ _ _ hb11, incidenceMatrix_ne_zero_iff] at h11
    simp only [scParityCheckOfInterval, scParityCheckOfIndexSeq,
      scParityCheckMatrix_apply_of_mem _ _ _ _ _ hb12, incidenceMatrix_ne_zero_iff] at h12
    simp only [scParityCheckOfInterval, scParityCheckOfIndexSeq,
      scParityCheckMatrix_apply_of_mem _ _ _ _ _ hb21, incidenceMatrix_ne_zero_iff] at h21
    simp only [scParityCheckOfInterval, scParityCheckOfIndexSeq,
      scParityCheckMatrix_apply_of_mem _ _ _ _ _ hb22, incidenceMatrix_ne_zero_iff] at h22
    have hi : i₁ ≠ i₂ := by
      intro hieq
      subst hieq
      have ht : t₁ = t₂ := by omega
      exact hr (Prod.ext ht rfl)
    have hj : j₁ ≠ j₂ := by
      intro hjeq
      subst hjeq
      have hs : s₁ = s₂ := by omega
      exact hc (Prod.ext hs rfl)
    exact hE hi hj (by omega)

/-- Girth-at-least-$6$ characterization corresponding to Theorem 1 (`\ref{thm0}`). -/
theorem scParityCheckOfInterval_six_le_egirth_iff {p q : ℕ}
    (E : Matrix (Fin p) (Fin q) ℕ) (i₀ w : ℕ)
    (hI : ∀ i j, i₀ ≤ E i j ∧ E i j ≤ i₀ + w) :
    (6 : ℕ∞) ≤
        (PaperLib.InformationTheory.tannerGraph (scParityCheckOfInterval E i₀ w)).egirth ↔
      IsFourCycleFreeMatrix E :=
  (PaperLib.Matrix.six_le_tannerGraph_egirth_iff _).trans
    (scParityCheckOfInterval_isTannerFourCycleFree_iff E i₀ w hI)

/-- Terminated SC-LDPC parity-check matrices $\mathcal{H}^{(L)}(E)$ inherit Tanner $4$-cycle
freeness (and extended girth $\ge 6$) from any $4$-cycle free matrix $E$. -/
theorem terminatedSCParityCheckOfInterval_isTannerFourCycleFree {p q : ℕ} (L : ℕ)
    (E : Matrix (Fin p) (Fin q) ℕ) (i₀ w : ℕ)
    (hI : ∀ i j, i₀ ≤ E i j ∧ E i j ≤ i₀ + w) (hE : IsFourCycleFreeMatrix E) :
    PaperLib.Matrix.IsTannerFourCycleFree (terminatedSCParityCheckOfInterval L E i₀ w) := by
  rw [terminatedSCParityCheckOfInterval, terminatedSCParityCheckOfIndexSeq,
    terminatedSCParityCheckMatrix_eq_submatrix]
  exact ((scParityCheckOfInterval_isTannerFourCycleFree_iff E i₀ w hI).mpr hE).submatrix
    (Fin.val_injective.prodMap Function.injective_id)
    (Fin.val_injective.prodMap Function.injective_id)

/-! ### Example 1 (`eq2`, lines 182–200 and 245–279) -/

/-- The $3 \times 4$ integer matrix $E$ from Eq. `eq2` and Example 1. -/
def example1Matrix : Matrix (Fin 3) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 3
    | 0, 1 => 0
    | 0, 2 => 1
    | 0, 3 => 3
    | 1, 0 => 4
    | 1, 1 => 3
    | 1, 2 => 3
    | 1, 3 => 0
    | 2, 0 => 4
    | 2, 1 => 0
    | 2, 2 => 5
    | _, _ => 5

/-- Every entry of `example1Matrix` lies in the interval `[0, 5]`. -/
theorem example1Matrix_mem_interval (i : Fin 3) (j : Fin 4) :
    0 ≤ example1Matrix i j ∧ example1Matrix i j ≤ 0 + 5 := by
  fin_cases i <;> fin_cases j <;> decide

/-- `example1Matrix` is $4$-cycle free. -/
theorem isFourCycleFreeMatrix_example1Matrix : IsFourCycleFreeMatrix example1Matrix := by
  intro i₁ i₂ j₁ j₂ hi hj
  revert hi hj
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide

/-- The SC-LDPC Tanner graph $\mathcal{T}(\mathcal{H}_1(E))$ for `example1Matrix` has extended
girth at least $6$ (Example 1). -/
theorem six_le_egirth_example1SC :
    (6 : ℕ∞) ≤
      (PaperLib.InformationTheory.tannerGraph
        (scParityCheckOfInterval example1Matrix 0 5)).egirth :=
  (scParityCheckOfInterval_six_le_egirth_iff example1Matrix 0 5 example1Matrix_mem_interval).mpr
    isFourCycleFreeMatrix_example1Matrix

end IncidenceConstruction

end Papers.arxiv_2310_12657
