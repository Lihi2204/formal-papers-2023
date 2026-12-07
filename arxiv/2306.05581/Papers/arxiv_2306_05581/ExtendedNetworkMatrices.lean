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

public import Papers.arxiv_2306_05581.ExtendedNetworkModel

import Mathlib.Tactic.Linarith

/-!
# Extended Air Transportation Network Matrices

Link- and node-disrupted reformulated incidence, capacity, adjacency, and demand-indicator
matrices from Section 3.3 of Wei, Gao, Clarke, and Topcu
(`arXiv:2306.05581v2`). Core backup-graph types live in `ExtendedNetworkModel`.

## Main declarations

- **Link-disrupted network (`\label{eq:E_e}`–`\label{eq:Delta_e}`)**:
  `linkDisruptedIncidence`, `linkDisruptedBackupTop`, `linkDisruptedBackupBot`,
  `colSum_linkDisruptedIncidence_eq_zero`, `backupCapEForLink`, `backupCapEForLink_nonneg`,
  `backupCapEForLink_eq_of_bipartite`, `linkDisruptedIncidence_active_of_isDetourQualified`,
  `extCapVOfLink`, `extCapEOfLink`, `extDestIndicator`, `extOrigIndicator`. Note that
  `main_TRB.tex:1048` writes `2` for inactive backup link entries of `C^{\mathcal{E}^t}(e_3, 1)`
  where `\eqref{eq:cap_e_add}` gives `0`.
- **Node-disrupted network (`\label{eq:cap_v_add}`–`\label{eq:ext_v}`)**:
  `adjBackupMatrix`, `adjBackupMatrix_apply_rev`, `adjBackupMatrix_nonneg`,
  `nodeDisruptedAddCapV`, `extCapVOfNode`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2306_05581

/-! ### Case 1: Link disruption reformulation (`\label{eq:E_e}`–`\label{eq:flow_cons_e}`) -/

section LinkDisruption

/-- Reformulated `(N_V + N_Vb) × (N_E + N_Eb)` incidence matrix `E'(e^a)` when original link
`e_a` is disturbed, retaining original columns and only those backup link
columns incident to `\tau_{e^a}` or `\sigma_{e^a}`. -/
def linkDisruptedIncidence {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e_a : Fin N_E) : Matrix (Fin (N_V + N_Vb)) (Fin (N_E + N_Eb)) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases
    (fun j₀ ↦ Fin.addCases (fun i₀ ↦ incidenceMatrix G i₀ j₀) (fun _ ↦ 0) i)
    (fun l ↦ let u_a := Fin.castAdd N_Vb (G.src e_a); let w_a := Fin.castAdd N_Vb (G.tgt e_a)
      if i = u_a ∧ B.backupTail l = u_a then -1
      else if B.backupTail l = u_a ∧ i = B.backupHead l then 1
      else if i = w_a ∧ B.backupHead l = w_a then 1
      else if B.backupHead l = w_a ∧ i = B.backupTail l then -1 else 0) j

lemma linkDisruptedIncidence_def {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e_a : Fin N_E) :
    linkDisruptedIncidence G B e_a = Matrix.of (fun i j ↦ Fin.addCases
      (fun j₀ ↦ Fin.addCases (fun i₀ ↦ incidenceMatrix G i₀ j₀) (fun _ ↦ 0) i)
      (fun l ↦ let u_a := Fin.castAdd N_Vb (G.src e_a); let w_a := Fin.castAdd N_Vb (G.tgt e_a)
        if i = u_a ∧ B.backupTail l = u_a then -1
        else if B.backupTail l = u_a ∧ i = B.backupHead l then 1
        else if i = w_a ∧ B.backupHead l = w_a then 1
        else if B.backupHead l = w_a ∧ i = B.backupTail l then -1 else 0) j) := rfl

lemma linkDisruptedIncidence_apply {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e_a : Fin N_E) (i : Fin (N_V + N_Vb)) (j : Fin (N_E + N_Eb)) :
    linkDisruptedIncidence G B e_a i j = Fin.addCases
      (fun j₀ ↦ Fin.addCases (fun i₀ ↦ incidenceMatrix G i₀ j₀) (fun _ ↦ 0) i)
      (fun l ↦ let u_a := Fin.castAdd N_Vb (G.src e_a); let w_a := Fin.castAdd N_Vb (G.tgt e_a)
        if i = u_a ∧ B.backupTail l = u_a then -1
        else if B.backupTail l = u_a ∧ i = B.backupHead l then 1
        else if i = w_a ∧ B.backupHead l = w_a then 1
        else if B.backupHead l = w_a ∧ i = B.backupTail l then -1 else 0) j := rfl

@[simp] lemma linkDisruptedIncidence_castAdd_castAdd {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e_a : Fin N_E) (i : Fin N_V) (j : Fin N_E) :
    linkDisruptedIncidence G B e_a (Fin.castAdd N_Vb i) (Fin.castAdd N_Eb j) =
      incidenceMatrix G i j := by simp [linkDisruptedIncidence_apply]

@[simp] lemma linkDisruptedIncidence_natAdd_castAdd {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e_a : Fin N_E) (b : Fin N_Vb) (j : Fin N_E) :
    linkDisruptedIncidence G B e_a (Fin.natAdd N_V b) (Fin.castAdd N_Eb j) = 0 := by
  simp [linkDisruptedIncidence_apply]

/-- Top-right `N_V × N_Eb` backup block `E^{b,1}(e^a)` of `E'(e^a)`. -/
def linkDisruptedBackupTop {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e_a : Fin N_E) : Matrix (Fin N_V) (Fin N_Eb) ℝ :=
  Matrix.of fun i l ↦ linkDisruptedIncidence G B e_a (Fin.castAdd N_Vb i) (Fin.natAdd N_E l)

lemma linkDisruptedBackupTop_def {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e_a : Fin N_E) :
    linkDisruptedBackupTop G B e_a = Matrix.of (fun i l ↦
      linkDisruptedIncidence G B e_a (Fin.castAdd N_Vb i) (Fin.natAdd N_E l)) := rfl

@[simp] lemma linkDisruptedIncidence_castAdd_natAdd {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e_a : Fin N_E) (i : Fin N_V) (l : Fin N_Eb) :
    linkDisruptedIncidence G B e_a (Fin.castAdd N_Vb i) (Fin.natAdd N_E l) =
      linkDisruptedBackupTop G B e_a i l := rfl

/-- Bottom-right `N_Vb × N_Eb` backup block `E^{b,2}(e^a)` of `E'(e^a)`. -/
def linkDisruptedBackupBot {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e_a : Fin N_E) : Matrix (Fin N_Vb) (Fin N_Eb) ℝ :=
  Matrix.of fun b l ↦ linkDisruptedIncidence G B e_a (Fin.natAdd N_V b) (Fin.natAdd N_E l)

lemma linkDisruptedBackupBot_def {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e_a : Fin N_E) :
    linkDisruptedBackupBot G B e_a = Matrix.of (fun b l ↦
      linkDisruptedIncidence G B e_a (Fin.natAdd N_V b) (Fin.natAdd N_E l)) := rfl

@[simp] lemma linkDisruptedIncidence_natAdd_natAdd {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e_a : Fin N_E) (b : Fin N_Vb) (l : Fin N_Eb) :
    linkDisruptedIncidence G B e_a (Fin.natAdd N_V b) (Fin.natAdd N_E l) =
      linkDisruptedBackupBot G B e_a b l := rfl

/-- Simplified entry formula for the backup-node block `E^{b,2}(e^a)`. -/
theorem linkDisruptedBackupBot_apply {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e_a : Fin N_E) (b : Fin N_Vb) (l : Fin N_Eb) :
    linkDisruptedBackupBot G B e_a b l =
      if B.backupTail l = Fin.castAdd N_Vb (G.src e_a) ∧ B.backupHead l = Fin.natAdd N_V b then
        1
      else if B.backupTail l = Fin.natAdd N_V b ∧ B.backupHead l = Fin.castAdd N_Vb (G.tgt e_a)
        then -1 else 0 := by
  have hne1 : Fin.natAdd N_V b ≠ Fin.castAdd N_Vb (G.src e_a) :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hne2 : Fin.natAdd N_V b ≠ Fin.castAdd N_Vb (G.tgt e_a) :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  simp only [linkDisruptedBackupBot_def, Matrix.of_apply, linkDisruptedIncidence_apply,
    Fin.addCases_right, hne1, false_and, ↓reduceIte, hne2]
  congr 1
  · simp [eq_comm]
  · congr 1; rw [and_comm, eq_comm (a := Fin.natAdd N_V b)]

/-- Under `G.IsLoopless` and `IsValidBackupInfrastructure B`, every column of
`linkDisruptedIncidence G B e_a` sums to `0`. -/
theorem colSum_linkDisruptedIncidence_eq_zero {N_V N_E N_Vb N_Eb : ℕ}
    {G : DirectedMultigraph (Fin N_V) (Fin N_E)} {B : BackupInfrastructure N_V N_Vb N_Eb}
    (hG : G.IsLoopless) (hB : IsValidBackupInfrastructure B) (e_a : Fin N_E) :
    UnitCommitment.colSum (linkDisruptedIncidence G B e_a) = 0 := by
  ext j
  simp only [UnitCommitment.colSum_apply, Pi.zero_apply]
  refine Fin.addCases (fun j₀ ↦ ?_) (fun l ↦ ?_) j
  · rw [Fin.sum_univ_add]
    have htop : ∑ i₀ : Fin N_V,
        linkDisruptedIncidence G B e_a (Fin.castAdd N_Vb i₀) (Fin.castAdd N_Eb j₀) = 0 := by
      simp_rw [linkDisruptedIncidence_castAdd_castAdd]
      simpa [UnitCommitment.colSum_apply] using congr_fun (colSum_incidenceMatrix_eq_zero hG) j₀
    have hbot : ∑ b : Fin N_Vb,
        linkDisruptedIncidence G B e_a (Fin.natAdd N_V b) (Fin.castAdd N_Eb j₀) = 0 := by
      simp
    rw [htop, hbot, add_zero]
  · have hbip := hB.bipartite_link l
    have hsplit : ∀ i : Fin (N_V + N_Vb),
        linkDisruptedIncidence G B e_a i (Fin.natAdd N_E l) =
          if B.backupTail l = Fin.castAdd N_Vb (G.src e_a) then
            (if i = B.backupHead l then (1 : ℝ) else 0) -
              (if i = Fin.castAdd N_Vb (G.src e_a) then 1 else 0)
          else if B.backupHead l = Fin.castAdd N_Vb (G.tgt e_a) then
            (if i = Fin.castAdd N_Vb (G.tgt e_a) then 1 else 0) -
              (if i = B.backupTail l then 1 else 0)
          else 0 := by
      intro i
      rw [linkDisruptedIncidence_apply, Fin.addCases_right]
      dsimp only
      by_cases htu : B.backupTail l = Fin.castAdd N_Vb (G.src e_a)
      · have hhead : N_V ≤ (B.backupHead l).val := by
          rcases hbip with ⟨_, hge⟩ | ⟨hge, _⟩
          · exact hge
          · rw [htu] at hge; simp at hge; omega
        have hne_th : Fin.castAdd N_Vb (G.src e_a) ≠ B.backupHead l :=
          fun heq ↦ by have := congrArg Fin.val heq; simp at this; omega
        have hne_hw : B.backupHead l ≠ Fin.castAdd N_Vb (G.tgt e_a) :=
          fun heq ↦ by have := congrArg Fin.val heq; simp at this; omega
        simp only [htu, hne_hw, and_true, true_and, and_false, false_and, ↓reduceIte]
        by_cases hiu : i = Fin.castAdd N_Vb (G.src e_a)
        · simp [hiu, hne_th]
        · by_cases hih : i = B.backupHead l <;> simp [hiu, hih, hne_th.symm]
      · by_cases hhw : B.backupHead l = Fin.castAdd N_Vb (G.tgt e_a)
        · have htail : N_V ≤ (B.backupTail l).val := by
            rcases hbip with ⟨_, hge⟩ | ⟨hge, _⟩
            · rw [hhw] at hge; simp at hge; omega
            · exact hge
          have hne_wt : Fin.castAdd N_Vb (G.tgt e_a) ≠ B.backupTail l :=
            fun heq ↦ by have := congrArg Fin.val heq; simp at this; omega
          simp only [htu, hhw, and_true, true_and, and_false, false_and, ↓reduceIte]
          by_cases hiw : i = Fin.castAdd N_Vb (G.tgt e_a)
          · simp [hiw, hne_wt]
          · by_cases hit : i = B.backupTail l <;> simp [hiw, hit, hne_wt.symm]
        · simp only [htu, hhw, and_false, false_and, ↓reduceIte]
    simp_rw [hsplit]
    split_ifs <;> simp [Finset.sum_sub_distrib]

/-- Backup link capacity vector `C^{\mathcal{E}^b}(e^a) = [E^{b,2}(e^a)_+ \odot
(C^{\mathcal{V}^b} \mathbf{1}_{N_{\mathcal{E}^b}}^T)]^T \mathbf{1}_{N_{\mathcal{V}^b}}`
under disruption of link `e_a`. -/
def backupCapEForLink {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) : Fin N_Eb → ℝ :=
  (entryAbs (linkDisruptedBackupBot G B e_a) ⊙ colBroadcast cVb (Fin N_Eb))ᵀ *ᵥ onesVec N_Vb

lemma backupCapEForLink_def {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) :
    backupCapEForLink G B cVb e_a = (entryAbs (linkDisruptedBackupBot G B e_a) ⊙
      colBroadcast cVb (Fin N_Eb))ᵀ *ᵥ onesVec N_Vb := rfl

@[simp, grind =]
lemma backupCapEForLink_apply {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) (l : Fin N_Eb) :
    backupCapEForLink G B cVb e_a l =
      ∑ b : Fin N_Vb, |linkDisruptedBackupBot G B e_a b l| * cVb b := by
  simp [backupCapEForLink_def, Matrix.mulVec, dotProduct, Matrix.hadamard_apply,
    entryAbs_apply, colBroadcast_apply, onesVec_apply]

/-- Every entry of `backupCapEForLink` is nonnegative whenever `cVb` is nonnegative. -/
theorem backupCapEForLink_nonneg {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b) (e_a : Fin N_E) (l : Fin N_Eb) :
    0 ≤ backupCapEForLink G B cVb e_a l := by
  rw [backupCapEForLink_apply]; exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (abs_nonneg _) (hcVb b)

/-- Alignment of `backupCapEForLink` with Assumption `\ref{assum:backup}` item 3: for any active
rerouting backup link `l` incident to `G.src e_a` or `G.tgt e_a` and backup node `b`, its link
capacity equals `cVb b`. -/
theorem backupCapEForLink_eq_of_bipartite {N_V N_E N_Vb N_Eb : ℕ}
    {G : DirectedMultigraph (Fin N_V) (Fin N_E)} {B : BackupInfrastructure N_V N_Vb N_Eb}
    (hG : G.IsLoopless) (hB : IsValidBackupInfrastructure B)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) (l : Fin N_Eb) {b : Fin N_Vb}
    (hl : (B.backupTail l = Fin.castAdd N_Vb (G.src e_a) ∧
        B.backupHead l = Fin.natAdd N_V b) ∨
      (B.backupTail l = Fin.natAdd N_V b ∧
        B.backupHead l = Fin.castAdd N_Vb (G.tgt e_a))) :
    backupCapEForLink G B cVb e_a l = cVb b := by
  have huv : Fin.castAdd N_Vb (G.src e_a) ≠ Fin.castAdd N_Vb (G.tgt e_a) :=
    fun h ↦ hG e_a (Fin.castAdd_injective _ N_Vb h)
  rw [backupCapEForLink_apply]
  refine (Finset.sum_eq_single b (fun b' _ hb' ↦ ?_)
    (fun hb ↦ False.elim (hb (Finset.mem_univ _)))).trans ?_
  · simp only [linkDisruptedBackupBot_apply]
    rcases hl with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · have hne_head : B.backupHead l ≠ Fin.natAdd N_V b' := fun heq ↦
        hb' (Fin.ext (by have := congrArg Fin.val (hh.symm.trans heq); simp at this; omega))
      have hne_tail : B.backupTail l ≠ Fin.natAdd N_V b' := fun heq ↦ by
        rcases hB.bipartite_link l with ⟨hlt, _⟩ | ⟨hge, _⟩
        · have := congrArg Fin.val heq; simp at this; omega
        · rw [ht] at hge; simp at hge; omega
      simp [hne_head, hne_tail]
    · have hne_tail : B.backupTail l ≠ Fin.natAdd N_V b' := fun heq ↦
        hb' (Fin.ext (by have := congrArg Fin.val (ht.symm.trans heq); simp at this; omega))
      have hne_head : B.backupHead l ≠ Fin.natAdd N_V b' := fun heq ↦ by
        rcases hB.bipartite_link l with ⟨_, hge⟩ | ⟨_, hlt⟩
        · rw [hh] at hge; simp at hge; omega
        · have := congrArg Fin.val heq; simp at this; omega
      simp [hne_head, hne_tail]
  · simp only [linkDisruptedBackupBot_apply]
    rcases hl with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · simp [ht, hh]
    · have hne : ¬ (B.backupTail l = Fin.castAdd N_Vb (G.src e_a) ∧
          B.backupHead l = Fin.natAdd N_V b) :=
        fun ⟨ht', hh'⟩ ↦ huv (ht'.symm.trans (ht.trans (hh'.symm.trans hh)))
      split_ifs <;> simp_all

/-- When backup vertiport `b` is detour-qualified for original link `e_a` under loopless `G`
and valid backup infrastructure `B`, there exist backup corridors `l₁, l₂ : Fin N_Eb` forming
the active two-hop path `G.src e_a → b → G.tgt e_a` in `linkDisruptedIncidence G B e_a` with
backup link capacities `cVb b`. -/
theorem linkDisruptedIncidence_active_of_isDetourQualified {N_V N_E N_Vb N_Eb : ℕ}
    {G : DirectedMultigraph (Fin N_V) (Fin N_E)} {B : BackupInfrastructure N_V N_Vb N_Eb}
    (hG : G.IsLoopless) (hB : IsValidBackupInfrastructure B)
    (cVb : Fin N_Vb → ℝ) {e_a : Fin N_E} {b : Fin N_Vb}
    (hdet : IsDetourQualified G B e_a b) :
    ∃ l₁ l₂ : Fin N_Eb,
      linkDisruptedIncidence G B e_a (Fin.castAdd N_Vb (G.src e_a)) (Fin.natAdd N_E l₁) = -1 ∧
      linkDisruptedIncidence G B e_a (Fin.natAdd N_V b) (Fin.natAdd N_E l₁) = 1 ∧
      linkDisruptedIncidence G B e_a (Fin.natAdd N_V b) (Fin.natAdd N_E l₂) = -1 ∧
      linkDisruptedIncidence G B e_a (Fin.castAdd N_Vb (G.tgt e_a)) (Fin.natAdd N_E l₂) = 1 ∧
      backupCapEForLink G B cVb e_a l₁ = cVb b ∧
      backupCapEForLink G B cVb e_a l₂ = cVb b := by
  rcases hdet with ⟨⟨l₁, ht₁, hh₁⟩, ⟨l₂, ht₂, hh₂⟩, _⟩
  have hne1 : Fin.natAdd N_V b ≠ Fin.castAdd N_Vb (G.src e_a) :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hne2 : Fin.natAdd N_V b ≠ Fin.castAdd N_Vb (G.tgt e_a) :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hsw : Fin.castAdd N_Vb (G.tgt e_a) ≠ Fin.castAdd N_Vb (G.src e_a) :=
    fun h ↦ hG e_a (Fin.castAdd_injective _ N_Vb h).symm
  refine ⟨l₁, l₂, ?_, ?_, ?_, ?_,
    backupCapEForLink_eq_of_bipartite hG hB cVb e_a l₁ (Or.inl ⟨ht₁, hh₁⟩),
    backupCapEForLink_eq_of_bipartite hG hB cVb e_a l₂ (Or.inr ⟨ht₂, hh₂⟩)⟩
  · rw [linkDisruptedIncidence_apply]; simp only [Fin.addCases_right, ht₁, and_self, ↓reduceIte]
  · rw [linkDisruptedIncidence_apply]
    simp only [Fin.addCases_right, hne1, false_and, ↓reduceIte, ht₁, hh₁, and_self]
  · rw [linkDisruptedIncidence_apply]
    simp only [Fin.addCases_right, hne1, false_and, ↓reduceIte, ht₂, hne2, hh₂, and_self]
  · rw [linkDisruptedIncidence_apply]
    simp only [Fin.addCases_right, hsw, false_and, ↓reduceIte, ht₂, hne1, hh₂, and_self]

/-- Extended node capacity vector `C^{\mathcal{V}^t}(e^a, k)` concatenating `C^{\mathcal{V}}_0`
and `C^{\mathcal{V}^b}`. -/
def extCapVOfLink {N_V N_E N_S N_Vb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (cVb : Fin N_Vb → ℝ) : Fin (N_V + N_Vb) → ℝ :=
  Fin.addCases N.capV cVb

lemma extCapVOfLink_def {N_V N_E N_S N_Vb : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (cVb : Fin N_Vb → ℝ) : extCapVOfLink N cVb = Fin.addCases N.capV cVb := rfl

@[simp] lemma extCapVOfLink_castAdd {N_V N_E N_S N_Vb : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (cVb : Fin N_Vb → ℝ) (i : Fin N_V) :
    extCapVOfLink N cVb (Fin.castAdd N_Vb i) = N.capV i := by simp [extCapVOfLink_def]

@[simp] lemma extCapVOfLink_natAdd {N_V N_E N_S N_Vb : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (cVb : Fin N_Vb → ℝ) (b : Fin N_Vb) :
    extCapVOfLink N cVb (Fin.natAdd N_V b) = cVb b := by simp [extCapVOfLink_def]

theorem extCapVOfLink_nonneg {N_V N_E N_S N_Vb : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    (i : Fin (N_V + N_Vb)) : 0 ≤ extCapVOfLink N cVb i := by
  refine Fin.addCases (fun i₀ ↦ ?_) (fun b ↦ ?_) i
  · rw [extCapVOfLink_castAdd]; exact (hN.capV_pos i₀).le
  · rw [extCapVOfLink_natAdd]; exact hcVb b

/-- Extended link capacity vector `C^{\mathcal{E}^t}(e^a, k)` concatenating
`C^{\mathcal{E}}(e^a, k)` and `C^{\mathcal{E}^b}(e^a)`. -/
def extCapEOfLink {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) (k : Fin (N.kE e_a)) : Fin (N_E + N_Eb) → ℝ :=
  Fin.addCases (N.disturbedCapE (.link e_a k)) (backupCapEForLink N.graph B cVb e_a)

lemma extCapEOfLink_def {N_V N_E N_S N_Vb N_Eb : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (B : BackupInfrastructure N_V N_Vb N_Eb) (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E)
    (k : Fin (N.kE e_a)) : extCapEOfLink N B cVb e_a k =
      Fin.addCases (N.disturbedCapE (.link e_a k)) (backupCapEForLink N.graph B cVb e_a) := rfl

@[simp] lemma extCapEOfLink_castAdd {N_V N_E N_S N_Vb N_Eb : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (B : BackupInfrastructure N_V N_Vb N_Eb) (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E)
    (k : Fin (N.kE e_a)) (j : Fin N_E) :
    extCapEOfLink N B cVb e_a k (Fin.castAdd N_Eb j) = N.disturbedCapE (.link e_a k) j := by
  simp [extCapEOfLink_def]

@[simp] lemma extCapEOfLink_natAdd {N_V N_E N_S N_Vb N_Eb : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (B : BackupInfrastructure N_V N_Vb N_Eb) (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E)
    (k : Fin (N.kE e_a)) (l : Fin N_Eb) :
    extCapEOfLink N B cVb e_a k (Fin.natAdd N_E l) = backupCapEForLink N.graph B cVb e_a l := by
  simp [extCapEOfLink_def]

theorem extCapEOfLink_nonneg {N_V N_E N_S N_Vb N_Eb : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ}
    (hcVb : ∀ b, 0 ≤ cVb b) (e_a : Fin N_E) (k : Fin (N.kE e_a)) (j : Fin (N_E + N_Eb)) :
    0 ≤ extCapEOfLink N B cVb e_a k j := by
  refine Fin.addCases (fun j₀ ↦ ?_) (fun l ↦ ?_) j
  · rw [extCapEOfLink_castAdd]; exact N.moment_capE_nonneg hN (.link e_a k) j₀
  · rw [extCapEOfLink_natAdd]; exact backupCapEForLink_nonneg N.graph B hcVb e_a l

/-- Zero-padded destination indicating matrix `\Delta_1'(e^a)`. -/
def extDestIndicator {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) (N_Vb : ℕ) :
    Matrix (Fin (N_V + N_Vb)) (Fin N_S) ℝ := padZeroRows N_Vb (destIndicator N.demands)

lemma extDestIndicator_def {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) (N_Vb : ℕ) :
    extDestIndicator N N_Vb = padZeroRows N_Vb (destIndicator N.demands) := rfl

/-- Zero-padded origin indicating matrix `\Delta_2'(e^a)`. -/
def extOrigIndicator {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) (N_Vb : ℕ) :
    Matrix (Fin (N_V + N_Vb)) (Fin N_S) ℝ := padZeroRows N_Vb (origIndicator N.demands)

lemma extOrigIndicator_def {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) (N_Vb : ℕ) :
    extOrigIndicator N N_Vb = padZeroRows N_Vb (origIndicator N.demands) := rfl

end LinkDisruption

/-! ### Case 2: Node disruption reformulation (`\label{eq:cap_v_add}`–`\label{eq:flow_cons_v}`) -/

section NodeDisruption

/-- `N_V × N_Vb` adjacency indicator matrix `\Delta^{adj}` with `(i, b)`-entry `1` if backup
node `b` connects directly to original node `i`, and `0` otherwise. -/
def adjBackupMatrix {N_V N_Vb N_Eb : ℕ} (B : BackupInfrastructure N_V N_Vb N_Eb) :
    Matrix (Fin N_V) (Fin N_Vb) ℝ := Matrix.of fun i b ↦ if ∃ l : Fin N_Eb,
  B.backupTail l = Fin.castAdd N_Vb i ∧ B.backupHead l = Fin.natAdd N_V b then 1 else 0

lemma adjBackupMatrix_def {N_V N_Vb N_Eb : ℕ} (B : BackupInfrastructure N_V N_Vb N_Eb) :
    adjBackupMatrix B = Matrix.of (fun i b ↦ if ∃ l : Fin N_Eb,
      B.backupTail l = Fin.castAdd N_Vb i ∧ B.backupHead l = Fin.natAdd N_V b then 1 else 0) :=
  rfl

@[simp, grind =] lemma adjBackupMatrix_apply {N_V N_Vb N_Eb : ℕ}
    (B : BackupInfrastructure N_V N_Vb N_Eb) (i : Fin N_V) (b : Fin N_Vb) :
    adjBackupMatrix B i b = if ∃ l : Fin N_Eb,
      B.backupTail l = Fin.castAdd N_Vb i ∧ B.backupHead l = Fin.natAdd N_V b then 1 else 0 :=
  rfl

/-- By link symmetry in `IsValidBackupInfrastructure`, `adjBackupMatrix B i b` also indicates
existence of a reverse backup corridor from `b` to `i`. -/
theorem adjBackupMatrix_apply_rev {N_V N_Vb N_Eb : ℕ}
    {B : BackupInfrastructure N_V N_Vb N_Eb} (hB : IsValidBackupInfrastructure B)
    (i : Fin N_V) (b : Fin N_Vb) :
    adjBackupMatrix B i b = if ∃ l : Fin N_Eb,
      B.backupTail l = Fin.natAdd N_V b ∧ B.backupHead l = Fin.castAdd N_Vb i then 1 else 0 := by
  have heqv : (∃ l : Fin N_Eb, B.backupTail l = Fin.castAdd N_Vb i ∧
      B.backupHead l = Fin.natAdd N_V b) ↔ (∃ l : Fin N_Eb, B.backupTail l = Fin.natAdd N_V b ∧
      B.backupHead l = Fin.castAdd N_Vb i) := by
    constructor <;> · rintro ⟨l, ht, hh⟩; obtain ⟨l', ht', hh'⟩ := hB.symmetric_link l
                      exact ⟨l', ht'.trans hh, hh'.trans ht⟩
  simp only [adjBackupMatrix_apply, heqv]

theorem adjBackupMatrix_nonneg {N_V N_Vb N_Eb : ℕ}
    (B : BackupInfrastructure N_V N_Vb N_Eb) (i : Fin N_V) (b : Fin N_Vb) :
    0 ≤ adjBackupMatrix B i b := by rw [adjBackupMatrix_apply]; split_ifs <;> norm_num

/-- Additional node capacity vector `C^{\mathcal{V}^b}(v^a) = \vec{e}_{N_{\mathcal{V}}}(v^a)
\odot (\Delta^{adj} C^{\mathcal{V}^b})` under disruption of node `v_a`. -/
def nodeDisruptedAddCapV {N_V N_Vb N_Eb : ℕ}
    (B : BackupInfrastructure N_V N_Vb N_Eb) (cVb : Fin N_Vb → ℝ) (v_a : Fin N_V) :
    Fin N_V → ℝ := fun i ↦ basisVec v_a i * (adjBackupMatrix B *ᵥ cVb) i

lemma nodeDisruptedAddCapV_def {N_V N_Vb N_Eb : ℕ} (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (v_a : Fin N_V) :
    nodeDisruptedAddCapV B cVb v_a = fun i ↦ basisVec v_a i * (adjBackupMatrix B *ᵥ cVb) i := rfl

@[simp, grind =] lemma nodeDisruptedAddCapV_apply {N_V N_Vb N_Eb : ℕ}
    (B : BackupInfrastructure N_V N_Vb N_Eb) (cVb : Fin N_Vb → ℝ) (v_a i : Fin N_V) :
    nodeDisruptedAddCapV B cVb v_a i = basisVec v_a i * (adjBackupMatrix B *ᵥ cVb) i := rfl

theorem nodeDisruptedAddCapV_nonneg {N_V N_Vb N_Eb : ℕ}
    (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    (v_a i : Fin N_V) : 0 ≤ nodeDisruptedAddCapV B cVb v_a i := by
  rw [nodeDisruptedAddCapV_apply, basisVec_apply]
  split_ifs
  · rw [one_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (adjBackupMatrix_nonneg B _ b) (hcVb b)
  · simp

/-- Extended node capacity vector `C^{\mathcal{V}^t}(v^a, k) = C^{\mathcal{V}}(v^a, k) +
C^{\mathcal{V}^b}(v^a)` when node `v_a` is disturbed. -/
def extCapVOfNode {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (v_a : Fin N_V) (k : Fin (N.kV v_a)) : Fin N_V → ℝ :=
  N.disturbedCapV (.node v_a k) + nodeDisruptedAddCapV B cVb v_a

lemma extCapVOfNode_def {N_V N_E N_S N_Vb N_Eb : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (B : BackupInfrastructure N_V N_Vb N_Eb) (cVb : Fin N_Vb → ℝ) (v_a : Fin N_V)
    (k : Fin (N.kV v_a)) :
    extCapVOfNode N B cVb v_a k = N.disturbedCapV (.node v_a k) + nodeDisruptedAddCapV B cVb v_a :=
  rfl

theorem extCapVOfNode_nonneg {N_V N_E N_S N_Vb N_Eb : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) (B : BackupInfrastructure N_V N_Vb N_Eb)
    {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b) (v_a : Fin N_V) (k : Fin (N.kV v_a))
    (i : Fin N_V) : 0 ≤ extCapVOfNode N B cVb v_a k i := by
  rw [extCapVOfNode_def, Pi.add_apply]
  exact add_nonneg (N.moment_capV_nonneg hN (.node v_a k) i)
    (nodeDisruptedAddCapV_nonneg B hcVb v_a i)

end NodeDisruption

end Papers.arxiv_2306_05581
