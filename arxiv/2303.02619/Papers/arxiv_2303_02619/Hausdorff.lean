module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanta Sarkar, Megha Pandey, Tanmoy Som,
   B. S. Choudhury, "Generalized Hausdorff metric on $S_{b}$-metric space and some fixed point
   results", arXiv:2303.02619, https://arxiv.org/abs/2303.02619. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02619.Basic

import Mathlib.Tactic

/-!
# Multi-Valued $S_b$-Metric Spaces and the Generalized Hausdorff $S_b$-Metric

This module formalizes Section 2 (`Multi-valued S_b-metric spaces`, labeled `\label{S3}`) of
Jayanta Sarkar, Megha Pandey, Tanmoy Som, and B. S. Choudhury, *Generalized Hausdorff metric on
$S_{b}$-metric space and some fixed point results* (`arXiv:2303.02619` / `arXiv:2303.02619v1`).

## Main declarations

- `Papers.arxiv_2303_02619.NonemptySubsets`,
  `Papers.arxiv_2303_02619.ClosedBoundedSubsets`: the families $\mathcal{N}(\mathcal{H})$ and
  $\mathcal{CB}(\mathcal{H})$ of nonempty and nonempty closed-bounded subsets.
- `Papers.arxiv_2303_02619.ptSetDist`, `Papers.arxiv_2303_02619.commonClosedNhd`,
  `Papers.arxiv_2303_02619.hausdorffRadii`, `Papers.arxiv_2303_02619.hausdorffSbDist`:
  equations (2.1)–(2.4) defining $D_b(h, R)$, $N(\varepsilon, P, R)$, $\mathcal{M}(P, R, Q)$,
  and $H_b(P, Q, R)$.
- `Papers.arxiv_2303_02619.lemma2_1`, `Papers.arxiv_2303_02619.remark2_2_four_mul`,
  `Papers.arxiv_2303_02619.remark2_2_three_mul`: Lemma 2.1 and Remark 2.2, proving
  $(\mathcal{CB}(\mathcal{H}), H_b, k)$ is a symmetric $S_b$-metric space for $k = 4s$ (and sharply
  $k = 3s$).
- `Papers.arxiv_2303_02619.lemma2_3`: Lemma 2.3, establishing
  $H_b(P, R, Q) = \inf \mathcal{M}(P, R, Q)$.

## Source correspondence

- `Sb_metric_space.tex` (`arXiv:2303.02619v1`), Section 2
  (`\label{S3}`, lines 227–340):
  - Section 2 definitions (lines 229–237): `NonemptySubsets`, `ClosedBoundedSubsets`, `ptSetDist`,
    `commonClosedNhd`, `hausdorffRadii`, `hausdorffSbDist`.
  - Lemma 2.1 (`\label{l2.1}`, lines 239–290): `hausdorffSbDist_eq_zero_subset_left`,
    `sup_ptSetDist_le_two_mul_s`, `max_sup_ptSetDist_le_four_mul_s`, `lemma2_1_four_mul`,
    `lemma2_1`.
  - Remark 2.2 (`\label{r1}`, lines 291–293): `remark2_2_four_mul`, `remark2_2_three_mul`.
  - Lemma 2.3 (`\label{l2.2}`, lines 295–340): `hausdorffSbDist_mem_hausdorffRadii_of_pos`,
    `hausdorffSbDist_le_of_mem_hausdorffRadii`, `lemma2_3`.

## Formalization Notes

None in Section 2 (in Lemma 2.3 at line 306, $H_b(P, R, Q) \in \mathcal{M}$ holds whenever
$H_b(P, R, Q) > 0$, while $H_b(P, R, Q) + \delta \in \mathcal{M}$ for all $\delta > 0$ gives
$H_b(P, R, Q) = \inf \mathcal{M}$ unconditionally including when $P = R = Q$).
-/

@[expose] public section

namespace Papers.arxiv_2303_02619

open PaperLib

/-! ### Hyperspace Families and Generalized Hausdorff $S_b$-Metric Definitions -/

section Definitions

variable {H : Type*}

/-- The family $\mathcal{N}(\mathcal{H})$ of nonempty subsets of $\mathcal{H}$. -/
def NonemptySubsets (H : Type*) : Type _ :=
  {P : Set H // P.Nonempty}

/-- Definitional unfolding of `NonemptySubsets`. -/
lemma nonemptySubsets_def (H : Type*) :
    NonemptySubsets H = {P : Set H // P.Nonempty} := rfl

/-- The hyperspace $\mathcal{CB}(\mathcal{H})$ of nonempty closed-bounded subsets of
$(\mathcal{H}, S_b)$. -/
abbrev ClosedBoundedSubsets (S_b : H → H → H → ℝ) : Type _ :=
  SbMetric.ClosedBoundedSubsets S_b

/-- Equation (2.1): point-to-set distance $D_b(h, R) = \inf \{S_b(h, h, r) : r \in R\}$. -/
noncomputable def ptSetDist (S_b : H → H → H → ℝ) (h : H) (R : Set H) : ℝ :=
  SbMetric.ptSetDist S_b h R

/-- Definitional unfolding of `ptSetDist`. -/
lemma ptSetDist_def (S_b : H → H → H → ℝ) (h : H) (R : Set H) :
    ptSetDist S_b h R = SbMetric.ptSetDist S_b h R := rfl

/-- Unfolding characterization of `ptSetDist`. -/
@[simp, grind =]
lemma ptSetDist_eq (S_b : H → H → H → ℝ) (h : H) (R : Set H) :
    ptSetDist S_b h R = SbMetric.ptSetDist S_b h R := rfl

/-- Equation (2.2): closed common $\varepsilon$-neighborhood
$N(\varepsilon, P, R) =
\{h \in \mathcal{H} : D_b(h, P) \le \varepsilon \wedge D_b(h, R) \le \varepsilon\}$. -/
def commonClosedNhd (S_b : H → H → H → ℝ) (ε : ℝ) (P R : Set H) : Set H :=
  SbMetric.commonClosedNhd S_b ε P R

/-- Definitional unfolding of `commonClosedNhd`. -/
lemma commonClosedNhd_def (S_b : H → H → H → ℝ) (ε : ℝ) (P R : Set H) :
    commonClosedNhd S_b ε P R = SbMetric.commonClosedNhd S_b ε P R := rfl

/-- Membership criterion for `commonClosedNhd`. -/
@[simp, grind =]
lemma mem_commonClosedNhd_iff {S_b : H → H → H → ℝ} {ε : ℝ} {P R : Set H} {h : H} :
    h ∈ commonClosedNhd S_b ε P R ↔ ptSetDist S_b h P ≤ ε ∧ ptSetDist S_b h R ≤ ε := Iff.rfl

/-- Equation (2.3): admissible positive radius set
$\mathcal{M}(P, R, Q) = \{\varepsilon > 0 : P \subseteq N(\varepsilon, R, Q) \wedge
R \subseteq N(\varepsilon, P, Q) \wedge Q \subseteq N(\varepsilon, P, R)\}$. -/
def hausdorffRadii (S_b : H → H → H → ℝ) (P R Q : Set H) : Set ℝ :=
  SbMetric.hausdorffRadii S_b P R Q

/-- Definitional unfolding of `hausdorffRadii`. -/
lemma hausdorffRadii_def (S_b : H → H → H → ℝ) (P R Q : Set H) :
    hausdorffRadii S_b P R Q = SbMetric.hausdorffRadii S_b P R Q := rfl

/-- Membership criterion for `hausdorffRadii`. -/
@[simp, grind =]
lemma mem_hausdorffRadii_iff {S_b : H → H → H → ℝ} {P R Q : Set H} {ε : ℝ} :
    ε ∈ hausdorffRadii S_b P R Q ↔ 0 < ε ∧ P ⊆ commonClosedNhd S_b ε R Q ∧
      R ⊆ commonClosedNhd S_b ε P Q ∧ Q ⊆ commonClosedNhd S_b ε P R := Iff.rfl

/-- Equation (2.4): generalized Hausdorff $S_b$-metric $H_b(P, Q, R)$ on
$\mathcal{CB}(\mathcal{H})$. -/
noncomputable def hausdorffSbDist (S_b : H → H → H → ℝ) (P Q R : Set H) : ℝ :=
  SbMetric.hausdorffSbDist S_b P Q R

/-- Definitional unfolding of `hausdorffSbDist`. -/
lemma hausdorffSbDist_def (S_b : H → H → H → ℝ) (P Q R : Set H) :
    hausdorffSbDist S_b P Q R = SbMetric.hausdorffSbDist S_b P Q R := rfl

/-- Unfolding characterization of `hausdorffSbDist`. -/
@[simp, grind =]
lemma hausdorffSbDist_eq (S_b : H → H → H → ℝ) (P Q R : Set H) :
    hausdorffSbDist S_b P Q R = SbMetric.hausdorffSbDist S_b P Q R := rfl

end Definitions

/-! ### Lemma 2.1 and Remark 2.2: $(\mathcal{CB}(\mathcal{H}), H_b, k)$ is an $S_b$-Metric Space -/

section Lemma2_1

variable {H : Type*}

/-- Intermediate step (2.2) in Lemma 2.1: if $H_b(P, R, Q) = 0$ for
$P, R, Q \in \mathcal{CB}(\mathcal{H})$, then $P \subseteq R$ and $P \subseteq Q$. -/
theorem hausdorffSbDist_eq_zero_subset_left {s : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) {P R Q : ClosedBoundedSubsets S_b}
    (h0 : hausdorffSbDist S_b P R Q = 0) :
    (P : Set H) ⊆ (R : Set H) ∧ (P : Set H) ⊆ (Q : Set H) := by
  rcases (hS.isSbMetric.hausdorffSbDist_eq_zero_iff hS.isSymmetric
    P.isClosedBoundedSet R.isClosedBoundedSet Q.isClosedBoundedSet).mp h0 with ⟨hPR, hRQ⟩
  exact ⟨hPR.subset, (hPR.trans hRQ).subset⟩

/-- Intermediate bound (2.5) in Lemma 2.1: for $P, R, M \in \mathcal{CB}(\mathcal{H})$,
$\sup_{p \in P} D_b(p, R) \le 2 s (H_b(P, P, M) + H_b(R, R, M))$. -/
theorem sup_ptSetDist_le_two_mul_s {s : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) (P R M : ClosedBoundedSubsets S_b) :
    sSup ((fun p ↦ ptSetDist S_b p R) '' (P : Set H)) ≤
      2 * s * (hausdorffSbDist S_b P P M + hausdorffSbDist S_b R R M) := by
  refine csSup_le (P.nonempty.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ : 0 < ε / (3 * s) := div_pos hε (by linarith [hS.isSbMetric.pos])
  rcases hS.isSbMetric.exists_mem_lt_of_hausdorffSbDist_lt hS.isSymmetric
    P.isClosedBoundedSet M.isClosedBoundedSet hp hδ with ⟨a, haM, hpa⟩
  rcases hS.isSbMetric.exists_mem_lt_of_hausdorffSbDist_lt hS.isSymmetric
    M.isClosedBoundedSet R.isClosedBoundedSet haM hδ with ⟨r, hrR, har⟩
  have hsymmMR : SbMetric.hausdorffSbDist S_b M M R = SbMetric.hausdorffSbDist S_b R R M :=
    (hS.isSbMetric.isSymmetric_hausdorffSbDist hS.isSymmetric).apply M R
  rw [hsymmMR] at har
  have hpr : ptSetDist S_b p R ≤ S_b p p r :=
    hS.isSbMetric.ptSetDist_le_of_mem hS.isSymmetric p hrR
  have htri : S_b p p r ≤ s * (2 * S_b p p a + S_b r r a) :=
    hS.isSbMetric.triangle_two p a r
  rw [hS.isSymmetric.apply r a] at htri
  have hmul : s * (2 * S_b p p a + S_b a a r) ≤
      2 * s * (hausdorffSbDist S_b P P M + hausdorffSbDist S_b R R M) + ε := by
    have hs0 : 0 ≤ s := hS.isSbMetric.b_nonneg
    have hsne : s ≠ 0 := hS.isSbMetric.pos.ne'
    have hHRM : 0 ≤ SbMetric.hausdorffSbDist S_b (R : Set H) R M :=
      hS.isSbMetric.hausdorffSbDist_nonneg hS.isSymmetric M
        R.isClosedBoundedSet R.isClosedBoundedSet
    have h2 : 2 * S_b p p a + S_b a a r ≤
        2 * (SbMetric.hausdorffSbDist S_b (P : Set H) P M +
          SbMetric.hausdorffSbDist S_b (R : Set H) R M) + 3 * (ε / (3 * s)) := by
      linarith
    calc
      s * (2 * S_b p p a + S_b a a r)
        ≤ s * (2 * (SbMetric.hausdorffSbDist S_b (P : Set H) P M +
            SbMetric.hausdorffSbDist S_b (R : Set H) R M) + 3 * (ε / (3 * s))) :=
          mul_le_mul_of_nonneg_left h2 hs0
      _ = 2 * s * (hausdorffSbDist S_b P P M + hausdorffSbDist S_b R R M) + ε := by
          simp only [hausdorffSbDist_eq]
          field_simp [hsne]
  exact hpr.trans (htri.trans hmul)

/-- Intermediate bound (2.7) in Lemma 2.1:
$\max\{\sup_{p \in P} D_b(p, R), \sup_{p \in P} D_b(p, Q)\} \le
4 s (H_b(P, P, M) + H_b(R, R, M) + H_b(Q, Q, M))$. -/
theorem max_sup_ptSetDist_le_four_mul_s {s : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) (P R Q M : ClosedBoundedSubsets S_b) :
    max (sSup ((fun p ↦ ptSetDist S_b p R) '' (P : Set H)))
        (sSup ((fun p ↦ ptSetDist S_b p Q) '' (P : Set H))) ≤
      4 * s * (hausdorffSbDist S_b P P M + hausdorffSbDist S_b R R M +
        hausdorffSbDist S_b Q Q M) := by
  have h1 := sup_ptSetDist_le_two_mul_s hS P R M
  have h2 := sup_ptSetDist_le_two_mul_s hS P Q M
  have hs0 : 0 ≤ s := hS.isSbMetric.b_nonneg
  have hP : 0 ≤ hausdorffSbDist S_b P P M :=
    hS.isSbMetric.hausdorffSbDist_nonneg hS.isSymmetric M P.isClosedBoundedSet P.isClosedBoundedSet
  have hR : 0 ≤ hausdorffSbDist S_b R R M :=
    hS.isSbMetric.hausdorffSbDist_nonneg hS.isSymmetric M R.isClosedBoundedSet R.isClosedBoundedSet
  have hQ : 0 ≤ hausdorffSbDist S_b Q Q M :=
    hS.isSbMetric.hausdorffSbDist_nonneg hS.isSymmetric M Q.isClosedBoundedSet Q.isClosedBoundedSet
  refine max_le ?_ ?_ <;> nlinarith

/-- Lemma 2.1: for a symmetric $S_b$-metric space $(\mathcal{H}, S_b, s)$,
$H_b$ is an $S_b$-metric on $\mathcal{CB}(\mathcal{H})$ with constant $k = 4 s$. -/
theorem lemma2_1_four_mul {s : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) :
    IsSbMetricSpace (4 * s)
      (fun P Q R : ClosedBoundedSubsets S_b ↦ hausdorffSbDist S_b P Q R) :=
  hS.isSbMetric.isSbMetric_four_mul_hausdorffSbDist hS.isSymmetric

/-- Lemma 2.1: if $(\mathcal{H}, S_b, s)$ is a symmetric $S_b$-metric space, then
there exists $k \ge 1$ such that $(\mathcal{CB}(\mathcal{H}), H_b, k)$ is an $S_b$-metric space. -/
theorem lemma2_1 {s : ℝ} {S_b : H → H → H → ℝ} (hS : IsSymmetricSbMetricSpace s S_b) :
    ∃ k : ℝ, 1 ≤ k ∧
      IsSbMetricSpace k (fun P Q R : ClosedBoundedSubsets S_b ↦ hausdorffSbDist S_b P Q R) :=
  ⟨4 * s, by linarith [hS.isSbMetric.one_le], lemma2_1_four_mul hS⟩

/-- Remark 2.2: $(\mathcal{CB}(\mathcal{H}), H_b, 4 s)$ is a symmetric $S_b$-metric
space. -/
theorem remark2_2_four_mul {s : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) :
    IsSymmetricSbMetricSpace (4 * s)
      (fun P Q R : ClosedBoundedSubsets S_b ↦ hausdorffSbDist S_b P Q R) :=
  ⟨lemma2_1_four_mul hS, hS.isSbMetric.isSymmetric_hausdorffSbDist hS.isSymmetric⟩

/-- Sharp strengthening of Remark 2.2: $(\mathcal{CB}(\mathcal{H}), H_b, 3 s)$ is already a
symmetric $S_b$-metric space. -/
theorem remark2_2_three_mul {s : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) :
    IsSymmetricSbMetricSpace (3 * s)
      (fun P Q R : ClosedBoundedSubsets S_b ↦ hausdorffSbDist S_b P Q R) :=
  ⟨hS.isSbMetric.isSbMetric_three_mul_hausdorffSbDist hS.isSymmetric,
    hS.isSbMetric.isSymmetric_hausdorffSbDist hS.isSymmetric⟩

end Lemma2_1

/-! ### Lemma 2.3: Infimal Characterization $H_b(P, R, Q) = \inf \mathcal{M}(P, R, Q)$ -/

section Lemma2_3

variable {H : Type*}

/-- Intermediate step (2.10)–(2.11) in Lemma 2.3: whenever $H_b(P, R, Q) > 0$, we have
$H_b(P, R, Q) \in \mathcal{M}(P, R, Q)$. -/
theorem hausdorffSbDist_mem_hausdorffRadii_of_pos {s : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) {P R Q : ClosedBoundedSubsets S_b}
    (hpos : 0 < hausdorffSbDist S_b P R Q) :
    hausdorffSbDist S_b P R Q ∈ hausdorffRadii S_b P R Q := by
  have hle := (hS.isSbMetric.hausdorffSbDist_le_iff hS.isSymmetric
    P.isClosedBoundedSet R.isClosedBoundedSet Q.isClosedBoundedSet).mp le_rfl
  rcases hle with ⟨hPQ, hPR, hQP, hQR, hRP, hRQ⟩
  exact ⟨hpos, fun p hp ↦ ⟨hPR p hp, hPQ p hp⟩,
    fun r hr ↦ ⟨hRP r hr, hRQ r hr⟩, fun q hq ↦ ⟨hQP q hq, hQR q hq⟩⟩

/-- Intermediate step (2.12)–(2.14) in Lemma 2.3: every $\varepsilon \in \mathcal{M}(P, R, Q)$
satisfies $H_b(P, R, Q) \le \varepsilon$. -/
theorem hausdorffSbDist_le_of_mem_hausdorffRadii {s : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) {P R Q : ClosedBoundedSubsets S_b}
    {ε : ℝ} (hε : ε ∈ hausdorffRadii S_b P R Q) :
    hausdorffSbDist S_b P R Q ≤ ε := by
  rcases hε with ⟨_, hsubP, hsubR, hsubQ⟩
  rw [hausdorffSbDist_eq, hS.isSbMetric.hausdorffSbDist_le_iff hS.isSymmetric
    P.isClosedBoundedSet R.isClosedBoundedSet Q.isClosedBoundedSet]
  exact ⟨fun p hp ↦ (hsubP hp).2, fun p hp ↦ (hsubP hp).1,
    fun q hq ↦ (hsubQ hq).1, fun q hq ↦ (hsubQ hq).2,
    fun r hr ↦ (hsubR hr).1, fun r hr ↦ (hsubR hr).2⟩

/-- Lemma 2.3: for every $P, R, Q \in \mathcal{CB}(\mathcal{H})$ in a symmetric
$S_b$-metric space $(\mathcal{H}, S_b, s)$, $H_b(P, R, Q) = \inf \mathcal{M}(P, R, Q)$. -/
theorem lemma2_3 {s : ℝ} {S_b : H → H → H → ℝ} (hS : IsSymmetricSbMetricSpace s S_b)
    (P R Q : ClosedBoundedSubsets S_b) :
    hausdorffSbDist S_b P R Q = sInf (hausdorffRadii S_b P R Q) :=
  hS.isSbMetric.hausdorffSbDist_eq_sInf_hausdorffRadii hS.isSymmetric
    P.isClosedBoundedSet R.isClosedBoundedSet Q.isClosedBoundedSet

end Lemma2_3

end Papers.arxiv_2303_02619
