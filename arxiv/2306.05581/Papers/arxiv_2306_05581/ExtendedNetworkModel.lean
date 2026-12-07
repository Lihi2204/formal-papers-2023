module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Qinshuang Wei, Zhenyu Gao, John-Paul Clarke, and Ufuk Topcu,
   "Risk-aware Urban Air Mobility Network Design with Overflow Redundancy",
   arXiv:2306.05581 (v2), https://arxiv.org/abs/2306.05581.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, statements, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2306_05581.BigMAndBilinear
public import Papers.arxiv_2306_05581.NetworkModel
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith

/-!
# Extended Air Transportation Network Model: Backup Infrastructure and Extended Graph

Formalization of the backup vertiport and corridor infrastructure, detour-ratio qualification,
and extended network graph (using `DirectedMultigraph`) from Section 3.3 of Wei, Gao, Clarke,
and Topcu (`arXiv:2306.05581v2`).

The link-disrupted and node-disrupted reformulated incidence, capacity, adjacency, and
demand-indicator matrices live in `Papers.arxiv_2306_05581.ExtendedNetworkMatrices`.

## Main declarations

- **Backup infrastructure and extended graph**:
  `Papers.arxiv_2306_05581.BackupInfrastructure`,
  `Papers.arxiv_2306_05581.IsValidBackupInfrastructure`,
  `Papers.arxiv_2306_05581.detourRatio`, `Papers.arxiv_2306_05581.one_le_detourRatio`,
  `Papers.arxiv_2306_05581.IsDetourQualified`, `Papers.arxiv_2306_05581.extendedGraph`,
  `Papers.arxiv_2306_05581.extendedGraph_noSelfLoops`.

## Source correspondence

Corresponds to `main_TRB.tex`
(Section 3.3):

- `\label{assum:backup}` and `\label{def:extended_network}`: `BackupInfrastructure`,
  `IsValidBackupInfrastructure`, `extendedGraph`, `extendedGraph_noSelfLoops`.
- `\label{assum:reroute}`: `detourRatio`, `one_le_detourRatio`, `IsDetourQualified`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2306_05581

/-! ### Backup infrastructure, detour qualification, and extended graph -/

section BackupGraph

/-- Candidate backup vertiports `\mathcal{V}^b`, backup corridors `\mathcal{E}^b`, planar
vertiport coordinates in `\mathbb{R}^2`, and detour distance-ratio bounds `[\underline{d}_1,
\overline{d}_2]`. -/
@[ext]
structure BackupInfrastructure (N_V N_Vb N_Eb : ℕ) where
  /-- Tail node `\tau_{e_j} \in \mathcal{V}^t` of each candidate backup link `j`. -/
  backupTail : Fin N_Eb → Fin (N_V + N_Vb)
  /-- Head node `\sigma_{e_j} \in \mathcal{V}^t` of each candidate backup link `j`. -/
  backupHead : Fin N_Eb → Fin (N_V + N_Vb)
  /-- Planar coordinates of original vertiports `\mathcal{V}` in `\mathbb{R}^2`. -/
  posV : Fin N_V → EuclideanSpace ℝ (Fin 2)
  /-- Planar coordinates of candidate backup vertiports `\mathcal{V}^b` in `\mathbb{R}^2`. -/
  posVb : Fin N_Vb → EuclideanSpace ℝ (Fin 2)
  /-- Lower threshold `\underline{d}_1` on the detour distance ratio. -/
  detourLower : ℝ
  /-- Upper threshold `\overline{d}_2` on the detour distance ratio. -/
  detourUpper : ℝ

/-- Validity predicate encoding the structural backup assumptions and
planar detour-ratio threshold bounds. -/
def IsValidBackupInfrastructure {N_V N_Vb N_Eb : ℕ}
    (B : BackupInfrastructure N_V N_Vb N_Eb) : Prop :=
  0 < N_Vb ∧ 0 < N_Eb ∧
    (∀ b : Fin N_Vb, ∃ v₀ : Fin N_V,
      (∃ l₁ : Fin N_Eb,
        B.backupTail l₁ = Fin.castAdd N_Vb v₀ ∧ B.backupHead l₁ = Fin.natAdd N_V b) ∧
      (∃ l₂ : Fin N_Eb,
        B.backupTail l₂ = Fin.natAdd N_V b ∧ B.backupHead l₂ = Fin.castAdd N_Vb v₀)) ∧
    (∀ l : Fin N_Eb,
      (∃ l' : Fin N_Eb, B.backupTail l' = B.backupHead l ∧ B.backupHead l' = B.backupTail l) ∧
      (((B.backupTail l).val < N_V ∧ N_V ≤ (B.backupHead l).val) ∨
        (N_V ≤ (B.backupTail l).val ∧ (B.backupHead l).val < N_V))) ∧
    Function.Injective B.posV ∧
    1 < B.detourLower ∧ B.detourLower ≤ B.detourUpper

lemma isValidBackupInfrastructure_def {N_V N_Vb N_Eb : ℕ}
    (B : BackupInfrastructure N_V N_Vb N_Eb) :
    IsValidBackupInfrastructure B =
      (0 < N_Vb ∧ 0 < N_Eb ∧
        (∀ b : Fin N_Vb, ∃ v₀ : Fin N_V,
          (∃ l₁ : Fin N_Eb,
            B.backupTail l₁ = Fin.castAdd N_Vb v₀ ∧ B.backupHead l₁ = Fin.natAdd N_V b) ∧
          (∃ l₂ : Fin N_Eb,
            B.backupTail l₂ = Fin.natAdd N_V b ∧ B.backupHead l₂ = Fin.castAdd N_Vb v₀)) ∧
        (∀ l : Fin N_Eb,
          (∃ l' : Fin N_Eb, B.backupTail l' = B.backupHead l ∧ B.backupHead l' = B.backupTail l) ∧
          (((B.backupTail l).val < N_V ∧ N_V ≤ (B.backupHead l).val) ∨
            (N_V ≤ (B.backupTail l).val ∧ (B.backupHead l).val < N_V))) ∧
        Function.Injective B.posV ∧
        1 < B.detourLower ∧ B.detourLower ≤ B.detourUpper) := rfl

lemma isValidBackupInfrastructure_iff {N_V N_Vb N_Eb : ℕ}
    (B : BackupInfrastructure N_V N_Vb N_Eb) :
    IsValidBackupInfrastructure B ↔
      0 < N_Vb ∧ 0 < N_Eb ∧
        (∀ b : Fin N_Vb, ∃ v₀ : Fin N_V,
          (∃ l₁ : Fin N_Eb,
            B.backupTail l₁ = Fin.castAdd N_Vb v₀ ∧ B.backupHead l₁ = Fin.natAdd N_V b) ∧
          (∃ l₂ : Fin N_Eb,
            B.backupTail l₂ = Fin.natAdd N_V b ∧ B.backupHead l₂ = Fin.castAdd N_Vb v₀)) ∧
        (∀ l : Fin N_Eb,
          (∃ l' : Fin N_Eb, B.backupTail l' = B.backupHead l ∧ B.backupHead l' = B.backupTail l) ∧
          (((B.backupTail l).val < N_V ∧ N_V ≤ (B.backupHead l).val) ∨
            (N_V ≤ (B.backupTail l).val ∧ (B.backupHead l).val < N_V))) ∧
        Function.Injective B.posV ∧
        1 < B.detourLower ∧ B.detourLower ≤ B.detourUpper := Iff.rfl

section BackupProjections
variable {N_V N_Vb N_Eb : ℕ} {B : BackupInfrastructure N_V N_Vb N_Eb}
lemma IsValidBackupInfrastructure.nVb_pos (hB : IsValidBackupInfrastructure B) : 0 < N_Vb := hB.1
lemma IsValidBackupInfrastructure.nEb_pos (hB : IsValidBackupInfrastructure B) : 0 < N_Eb :=
  hB.2.1
lemma IsValidBackupInfrastructure.connected_orig (hB : IsValidBackupInfrastructure B)
    (b : Fin N_Vb) : ∃ v₀ : Fin N_V,
      (∃ l₁ : Fin N_Eb,
        B.backupTail l₁ = Fin.castAdd N_Vb v₀ ∧ B.backupHead l₁ = Fin.natAdd N_V b) ∧
      (∃ l₂ : Fin N_Eb,
        B.backupTail l₂ = Fin.natAdd N_V b ∧ B.backupHead l₂ = Fin.castAdd N_Vb v₀) :=
  hB.2.2.1 b
lemma IsValidBackupInfrastructure.symmetric_link (hB : IsValidBackupInfrastructure B)
    (l : Fin N_Eb) :
    ∃ l' : Fin N_Eb, B.backupTail l' = B.backupHead l ∧ B.backupHead l' = B.backupTail l :=
  (hB.2.2.2.1 l).1
lemma IsValidBackupInfrastructure.bipartite_link (hB : IsValidBackupInfrastructure B)
    (l : Fin N_Eb) :
    ((B.backupTail l).val < N_V ∧ N_V ≤ (B.backupHead l).val) ∨
      (N_V ≤ (B.backupTail l).val ∧ (B.backupHead l).val < N_V) :=
  (hB.2.2.2.1 l).2
lemma IsValidBackupInfrastructure.posV_injective (hB : IsValidBackupInfrastructure B) :
    Function.Injective B.posV := hB.2.2.2.2.1
lemma IsValidBackupInfrastructure.one_lt_detourLower (hB : IsValidBackupInfrastructure B) :
    1 < B.detourLower := hB.2.2.2.2.2.1
lemma IsValidBackupInfrastructure.detourLower_le_detourUpper
    (hB : IsValidBackupInfrastructure B) : B.detourLower ≤ B.detourUpper :=
  hB.2.2.2.2.2.2
end BackupProjections

/-- Euclidean detour distance ratio `(d(\tau_e, b) + d(b, \sigma_e)) / d(\tau_e, \sigma_e)`
for routing link `e` through backup vertiport `b`. -/
noncomputable def detourRatio {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e : Fin N_E) (b : Fin N_Vb) : ℝ :=
  (dist (B.posV (G.src e)) (B.posVb b) + dist (B.posVb b) (B.posV (G.tgt e))) /
    dist (B.posV (G.src e)) (B.posV (G.tgt e))

lemma detourRatio_def {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e : Fin N_E) (b : Fin N_Vb) :
    detourRatio G B e b =
      (dist (B.posV (G.src e)) (B.posVb b) + dist (B.posVb b) (B.posV (G.tgt e))) /
        dist (B.posV (G.src e)) (B.posV (G.tgt e)) := rfl

/-- By the Euclidean triangle inequality, the detour ratio is at least `1` whenever the
endpoints of `e` have distinct positions. -/
theorem one_le_detourRatio {N_V N_E N_Vb N_Eb : ℕ}
    {G : DirectedMultigraph (Fin N_V) (Fin N_E)} {B : BackupInfrastructure N_V N_Vb N_Eb}
    (hG : G.IsLoopless) (hinj : Function.Injective B.posV) (e : Fin N_E) (b : Fin N_Vb) :
    1 ≤ detourRatio G B e b := by
  rw [detourRatio_def]
  have hne : B.posV (G.src e) ≠ B.posV (G.tgt e) := fun h ↦ hG e (hinj h)
  have hpos : 0 < dist (B.posV (G.src e)) (B.posV (G.tgt e)) := dist_pos.mpr hne
  rw [one_le_div hpos]
  exact dist_triangle (B.posV (G.src e)) (B.posVb b) (B.posV (G.tgt e))

/-- Predicate asserting that backup node `b` provides a valid two-hop detour `(\tau_e, b)` and
`(b, \sigma_e)` for original link `e` within `[\underline{d}_1, \overline{d}_2]`. -/
def IsDetourQualified {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e : Fin N_E) (b : Fin N_Vb) : Prop :=
  (∃ l₁ : Fin N_Eb,
    B.backupTail l₁ = Fin.castAdd N_Vb (G.src e) ∧ B.backupHead l₁ = Fin.natAdd N_V b) ∧
  (∃ l₂ : Fin N_Eb,
    B.backupTail l₂ = Fin.natAdd N_V b ∧ B.backupHead l₂ = Fin.castAdd N_Vb (G.tgt e)) ∧
  B.detourLower ≤ detourRatio G B e b ∧ detourRatio G B e b ≤ B.detourUpper

lemma isDetourQualified_def {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e : Fin N_E) (b : Fin N_Vb) :
    IsDetourQualified G B e b =
      ((∃ l₁ : Fin N_Eb,
        B.backupTail l₁ = Fin.castAdd N_Vb (G.src e) ∧ B.backupHead l₁ = Fin.natAdd N_V b) ∧
      (∃ l₂ : Fin N_Eb,
        B.backupTail l₂ = Fin.natAdd N_V b ∧ B.backupHead l₂ = Fin.castAdd N_Vb (G.tgt e)) ∧
      B.detourLower ≤ detourRatio G B e b ∧ detourRatio G B e b ≤ B.detourUpper) := rfl

lemma isDetourQualified_iff {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e : Fin N_E) (b : Fin N_Vb) :
    IsDetourQualified G B e b ↔
      (∃ l₁ : Fin N_Eb,
        B.backupTail l₁ = Fin.castAdd N_Vb (G.src e) ∧ B.backupHead l₁ = Fin.natAdd N_V b) ∧
      (∃ l₂ : Fin N_Eb,
        B.backupTail l₂ = Fin.natAdd N_V b ∧ B.backupHead l₂ = Fin.castAdd N_Vb (G.tgt e)) ∧
      B.detourLower ≤ detourRatio G B e b ∧ detourRatio G B e b ≤ B.detourUpper := Iff.rfl

/-- The extended directed multigraph `\mathcal{G}^t = (\mathcal{V}^t, \mathcal{E}^t)` combining
all `N_V + N_Vb` nodes and `N_E + N_Eb` links. -/
def extendedGraph {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb) :
    DirectedMultigraph (Fin (N_V + N_Vb)) (Fin (N_E + N_Eb)) where
  src := Fin.addCases (fun j ↦ Fin.castAdd N_Vb (G.src j)) B.backupTail
  tgt := Fin.addCases (fun j ↦ Fin.castAdd N_Vb (G.tgt j)) B.backupHead

lemma extendedGraph_def {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb) :
    extendedGraph G B =
      ⟨Fin.addCases (fun j ↦ Fin.castAdd N_Vb (G.src j)) B.backupTail,
        Fin.addCases (fun j ↦ Fin.castAdd N_Vb (G.tgt j)) B.backupHead⟩ := rfl

@[simp]
lemma extendedGraph_src_castAdd {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (j : Fin N_E) :
    (extendedGraph G B).src (Fin.castAdd N_Eb j) = Fin.castAdd N_Vb (G.src j) := by
  simp [extendedGraph_def]

@[simp]
lemma extendedGraph_src_natAdd {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (l : Fin N_Eb) :
    (extendedGraph G B).src (Fin.natAdd N_E l) = B.backupTail l := by
  simp [extendedGraph_def]

@[simp]
lemma extendedGraph_tgt_castAdd {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (j : Fin N_E) :
    (extendedGraph G B).tgt (Fin.castAdd N_Eb j) = Fin.castAdd N_Vb (G.tgt j) := by
  simp [extendedGraph_def]

@[simp]
lemma extendedGraph_tgt_natAdd {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (l : Fin N_Eb) :
    (extendedGraph G B).tgt (Fin.natAdd N_E l) = B.backupHead l := by
  simp [extendedGraph_def]

/-- The extended graph `extendedGraph G B` is loopless whenever `G` is loopless and `B` is
valid. -/
theorem extendedGraph_noSelfLoops {N_V N_E N_Vb N_Eb : ℕ}
    {G : DirectedMultigraph (Fin N_V) (Fin N_E)} {B : BackupInfrastructure N_V N_Vb N_Eb}
    (hG : G.IsLoopless) (hB : IsValidBackupInfrastructure B) :
    (extendedGraph G B).IsLoopless := by
  intro j
  refine Fin.addCases (fun j₀ ↦ ?_) (fun l ↦ ?_) j
  · simp only [extendedGraph_src_castAdd, extendedGraph_tgt_castAdd]
    intro heq
    exact hG j₀ (Fin.ext (congrArg (Fin.val : Fin (N_V + N_Vb) → ℕ) heq))
  · simp only [extendedGraph_src_natAdd, extendedGraph_tgt_natAdd]
    intro heq
    have hval : (B.backupTail l).val = (B.backupHead l).val := congrArg Fin.val heq
    rcases hB.bipartite_link l with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

end BackupGraph

end Papers.arxiv_2306_05581
