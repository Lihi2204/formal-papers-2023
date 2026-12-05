module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.HypergraphExamples

/-!
# Twisted Section 5.3 Example $T_2$ and Source Erratum Disproof

Exact finite-$N$ formula, $N \to \infty$ convergence, and twisted covariance comparison for the
6-edge twisted test hypergraph $T_2$ (`\label{Sec:ExampleTwist}`, Figure `\ref{fig_1_Test_Graph}`),
together with an unconditional disproof of the inconsistent twist-inverse and extraneous-$\tau$
dependence formulas written in `arXiv:2307.11439v1`.

## Main declarations

- `exampleT2Part`, `exampleT2Part_card`, `exampleT2Part_output2_eq_input3`,
  `exampleT2Part_output1_eq_input4`: quotient partition for $T_2$.
- `entryTuple_exampleT2_pair23_iff`, `entryTuple_exampleT2_pair14_iff`,
  `entryTuple_exampleT2_pair05_iff`, `entryTuple_exampleT2_ne_across`: exact dependence classes.
- `tauZero_exampleT2_eq`, `tendsto_tauZero_exampleT2`, `tendsto_tauZero_exampleT2_sub_prod_phiN`:
  exact finite-$N$ injective trace and twisted covariance limit.
- `exampleT2_source_twist_counterexample`: standard-Lean-axioms disproof of the source twist
  equations at `tensor-hyper.tex:1037-1055`.

## Source correspondence

Formalizes the second half of Section 5.3 (`\label{Sec:ExampleTwist}`, Figure
`\ref{fig_1_Test_Graph}`) of `arXiv:2307.11439v1`.

## Formalization Notes

In `arXiv:2307.11439v1`, Section `\label{Sec:ExampleTwist}` (`tensor-hyper.tex:1037-1055`) mixes
$\eta_i$ and $\mu_i$, inserts an extraneous factor $\tau^{\varepsilon_6}$ in the $\{1, 6\}$
dependence relation at line 1039 (and line 1049), and writes inconsistent permutation inverses
$(\mu_1 \sqcup \mathrm{id})$, $(\mu_2 \sqcup \mu_1^{-1})$, $(\mathrm{id} \sqcup \mu_2^{-1})$
(which admit no solution $(\mu_1, \mu_2)$ for the $3$-cycle $\eta_2 = (1, 3, 2)$ even after
dropping $\tau^{\varepsilon_6}$), and miswrites left/right permutation multiplication inside
$M_{N,\cdot}$ at lines 1049–1055 (`exampleT2_source_twist_counterexample`).
-/

public section

open Filter Finset MeasureTheory
open scoped ComplexConjugate Matrix Topology

namespace Papers.arxiv_2307_11439

section TwistedExampleT2

private def exampleT2Key (k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k)) (p : Fin k × Fin 6) :
    Fin k × Fin 4 :=
  if h4 : p.2.val = 4 then (η₁⁻¹ p.1, (2 : Fin 4))
  else if h5 : p.2.val = 5 then (η₂⁻¹ p.1, (1 : Fin 4))
  else (p.1, ⟨p.2.val, by have := p.2.isLt; omega⟩)

/-- Vertex partition $\pi$ for the twisted Section 5.3 example $T_2 = T^\pi$, identifying the
$r$-th output of hyperedge $2$ (1-indexed $3$) with the $\eta_1(r)$-th input of hyperedge $3$
(1-indexed $4$), and the $r$-th output of hyperedge $1$ (1-indexed $2$) with the $\eta_2(r)$-th
input of hyperedge $4$ (1-indexed $5$). -/
def exampleT2Part (k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k)) :
    Finpartition (Finset.univ : Finset (Fin k × Fin 6)) :=
  kerPart (exampleT2Key k η₁ η₂)

theorem exampleT2Part_def (k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k)) :
    exampleT2Part k η₁ η₂ =
      kerPart (fun p : Fin k × Fin 6 ↦
        if h4 : p.2.val = 4 then (η₁⁻¹ p.1, (2 : Fin 4))
        else if h5 : p.2.val = 5 then (η₂⁻¹ p.1, (1 : Fin 4))
        else (p.1, ⟨p.2.val, by have := p.2.isLt; omega⟩)) := by
  rw [exampleT2Part]; rfl

@[simp] theorem mem_part_exampleT2Part_iff (k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k))
    (p q : Fin k × Fin 6) :
    q ∈ (exampleT2Part k η₁ η₂).part p ↔
      (if h4 : p.2.val = 4 then (η₁⁻¹ p.1, (2 : Fin 4))
       else if h5 : p.2.val = 5 then (η₂⁻¹ p.1, (1 : Fin 4))
       else (p.1, ⟨p.2.val, by have := p.2.isLt; omega⟩)) =
      (if h4 : q.2.val = 4 then (η₁⁻¹ q.1, (2 : Fin 4))
       else if h5 : q.2.val = 5 then (η₂⁻¹ q.1, (1 : Fin 4))
       else (q.1, ⟨q.2.val, by have := q.2.isLt; omega⟩)) := by
  rw [exampleT2Part, mem_part_kerPart_iff]; rfl

private lemma exampleT2Part_part_eq_iff (k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k))
    (p q : Fin k × Fin 6) :
    (exampleT2Part k η₁ η₂).part p = (exampleT2Part k η₁ η₂).part q ↔
      exampleT2Key k η₁ η₂ p = exampleT2Key k η₁ η₂ q := by
  rw [← (exampleT2Part k η₁ η₂).mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _),
    eq_comm, mem_part_exampleT2Part_iff]; rfl

/-- `exampleT2Part` identifies the $r$-th output `(r, 2)` of the 3rd edge with the $\eta_1(r)$-th
input `(η₁ r, 4)` of the 4th edge. -/
theorem exampleT2Part_output2_eq_input3 (k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k)) (r : Fin k) :
    (exampleT2Part k η₁ η₂).part (r, 2) = (exampleT2Part k η₁ η₂).part (η₁ r, 4) :=
  (exampleT2Part_part_eq_iff k η₁ η₂ _ _).2 (by simp [exampleT2Key])

/-- `exampleT2Part` identifies the $r$-th output `(r, 1)` of the 2nd edge with the $\eta_2(r)$-th
input `(η₂ r, 5)` of the 5th edge. -/
theorem exampleT2Part_output1_eq_input4 (k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k)) (r : Fin k) :
    (exampleT2Part k η₁ η₂).part (r, 1) = (exampleT2Part k η₁ η₂).part (η₂ r, 5) :=
  (exampleT2Part_part_eq_iff k η₁ η₂ _ _).2 (by simp [exampleT2Key])

/-- Number of quotient vertices of $T_2$: $|V_2^\pi| = 4k$ ($12$ when $k = 3$). -/
theorem exampleT2Part_card (k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k)) :
    (exampleT2Part k η₁ η₂).parts.card = 4 * k := by
  rw [exampleT2Part, card_parts_kerPart]
  have himg : Finset.univ.image (exampleT2Key k η₁ η₂) =
      (Finset.univ : Finset (Fin k × Fin 4)) := by
    ext ⟨r, c⟩; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    fin_cases c
    · exact ⟨(r, 0), by simp [exampleT2Key]⟩
    · exact ⟨(r, 1), by simp [exampleT2Key]⟩
    · exact ⟨(r, 2), by simp [exampleT2Key]⟩
    · exact ⟨(r, 3), by simp [exampleT2Key]⟩
  rw [himg, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

private lemma exampleT2_joinIdx_inj (k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool) (e : Fin 6)
    (he : e = 0 ∨ e = 1 ∨ e = 2) :
    Function.Injective (joinIdx
      (((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)).output e)
      (((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)).input e)) := by
  rw [joinIdx_injective_iff]
  rcases he with rfl | rfl | rfl <;>
  · refine ⟨fun r₁ r₂ h ↦ ?_, fun r₁ r₂ h ↦ ?_, fun r₁ r₂ h ↦ ?_⟩
    · have h' := congrArg Subtype.val h
      simp only [quotient_output, stripHypergraph_output] at h'
      have h'' := (exampleT2Part_part_eq_iff k η₁ η₂ _ _).1 h'
      simp only [exampleT2Key] at h''; exact (Prod.ext_iff.1 h'').1
    · have h' := congrArg Subtype.val h
      simp only [quotient_input, stripHypergraph_input] at h'
      have h'' := (exampleT2Part_part_eq_iff k η₁ η₂ _ _).1 h'
      simp only [exampleT2Key] at h''; exact (Prod.ext_iff.1 h'').1
    · have h' := congrArg Subtype.val h
      simp only [quotient_output, quotient_input, stripHypergraph_output,
        stripHypergraph_input] at h'
      have h'' := (exampleT2Part_part_eq_iff k η₁ η₂ _ _).1 h'
      simp [exampleT2Key] at h''

/-- In $T_2$, hyperedges $2$ and $3$ (1-indexed $3$ and $4$) lie in the same dependence class iff
`pairTwistMatch k (σ 2) (ε 2) (σ 3) (ε 3) η₁⁻¹`. -/
theorem entryTuple_exampleT2_pair23_iff (k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool) :
    entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) 2 =
        entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) 3 ↔
      pairTwistMatch k (σ 2) (ε 2) (σ 3) (ε 3) η₁⁻¹ := by
  rw [pairTwistMatch_iff]
  refine strip_quotient_entryTuple_eq_iff σ ε (exampleT2Part k η₁ η₂) 2 3 η₁⁻¹ 1
    (exampleT2_joinIdx_inj k η₁ η₂ σ ε 2 (Or.inr (Or.inr rfl))) ?_ ?_
  · funext r
    simp only [quotient_output, quotient_input, stripHypergraph_output, stripHypergraph_input,
      Function.comp_apply, Equiv.Perm.coe_one, id_eq]
    exact Subtype.ext ((exampleT2Part_part_eq_iff k η₁ η₂ _ _).2 (by simp [exampleT2Key]))
  · funext r
    simp only [quotient_output, quotient_input, stripHypergraph_output, stripHypergraph_input,
      Function.comp_apply]
    exact Subtype.ext ((exampleT2Part_part_eq_iff k η₁ η₂ _ _).2 (by simp [exampleT2Key]))

/-- In $T_2$, hyperedges $1$ and $4$ (1-indexed $2$ and $5$) lie in the same dependence class iff
their permutations match under the twist `permGluing η₂⁻¹ η₁⁻¹`. -/
theorem entryTuple_exampleT2_pair14_iff (k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool) :
    entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) 1 =
        entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) 4 ↔
      (if ε 1 then swapPerm k else 1) * σ 1 =
        permGluing η₂⁻¹ η₁⁻¹ * (if ε 4 then 1 else swapPerm k) * σ 4 := by
  refine strip_quotient_entryTuple_eq_iff σ ε (exampleT2Part k η₁ η₂) 1 4 η₂⁻¹ η₁⁻¹
    (exampleT2_joinIdx_inj k η₁ η₂ σ ε 1 (Or.inr (Or.inl rfl))) ?_ ?_
  · funext r
    simp only [quotient_output, quotient_input, stripHypergraph_output, stripHypergraph_input,
      Function.comp_apply]
    exact Subtype.ext ((exampleT2Part_part_eq_iff k η₁ η₂ _ _).2 (by simp [exampleT2Key]))
  · funext r
    simp only [quotient_output, quotient_input, stripHypergraph_output, stripHypergraph_input,
      Function.comp_apply]
    exact Subtype.ext ((exampleT2Part_part_eq_iff k η₁ η₂ _ _).2 (by simp [exampleT2Key]))

/-- In $T_2$, hyperedges $0$ and $5$ (1-indexed $1$ and $6$) lie in the same dependence class iff
their permutations match under the twist `permGluing 1 η₂⁻¹`. -/
theorem entryTuple_exampleT2_pair05_iff (k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool) :
    entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) 0 =
        entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) 5 ↔
      (if ε 0 then swapPerm k else 1) * σ 0 =
        permGluing 1 η₂⁻¹ * (if ε 5 then 1 else swapPerm k) * σ 5 := by
  refine strip_quotient_entryTuple_eq_iff σ ε (exampleT2Part k η₁ η₂) 0 5 1 η₂⁻¹
    (exampleT2_joinIdx_inj k η₁ η₂ σ ε 0 (Or.inl rfl)) ?_ ?_
  · funext r
    simp only [quotient_output, quotient_input, stripHypergraph_output, stripHypergraph_input,
      Function.comp_apply]
    exact Subtype.ext ((exampleT2Part_part_eq_iff k η₁ η₂ _ _).2 (by simp [exampleT2Key]))
  · funext r
    simp only [quotient_output, quotient_input, stripHypergraph_output, stripHypergraph_input,
      Function.comp_apply, Equiv.Perm.coe_one, id_eq]
    exact Subtype.ext ((exampleT2Part_part_eq_iff k η₁ η₂ _ _).2 (by simp [exampleT2Key]))

private lemma exampleT2_entryTuple_snd_mem {k : ℕ} (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool) (e : Fin 6) (s : Fin (2 * k)) :
    ∃ r : Fin k, ∃ c : Fin 4,
      (entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) e s).1 =
        (exampleT2Part k η₁ η₂).part (r, ⟨c.val, by omega⟩) ∧
      ((e = 1 ∨ e = 4) → c = 1 ∨ c = 2) ∧
      ((e = 2 ∨ e = 3) → c = 2 ∨ c = 3) ∧
      ((e = 0 ∨ e = 5) → c = 0 ∨ c = 1) := by
  obtain ⟨r, hr⟩ := strip_quotient_entryTuple_cases σ ε (exampleT2Part k η₁ η₂) e s
  fin_cases e <;> rcases hr with hr | hr
  · exact ⟨r, 0, hr, by simp⟩
  · exact ⟨r, 1, hr, by simp⟩
  · exact ⟨r, 1, hr, by simp⟩
  · exact ⟨r, 2, hr, by simp⟩
  · exact ⟨r, 2, hr, by simp⟩
  · exact ⟨r, 3, hr, by simp⟩
  · exact ⟨r, 3, hr, by simp⟩
  · refine ⟨η₁⁻¹ r, 2, hr.trans ((exampleT2Part_part_eq_iff k η₁ η₂ _ _).2 ?_), by simp⟩
    simp [exampleT2Key]
  · refine ⟨η₁⁻¹ r, 2, hr.trans ((exampleT2Part_part_eq_iff k η₁ η₂ _ _).2 ?_), by simp⟩
    simp [exampleT2Key]
  · refine ⟨η₂⁻¹ r, 1, hr.trans ((exampleT2Part_part_eq_iff k η₁ η₂ _ _).2 ?_), by simp⟩
    simp [exampleT2Key]
  · refine ⟨η₂⁻¹ r, 1, hr.trans ((exampleT2Part_part_eq_iff k η₁ η₂ _ _).2 ?_), by simp⟩
    simp [exampleT2Key]
  · exact ⟨r, 0, hr, by simp⟩

/-- For $k \ge 1$, hyperedges from distinct pairs among $\{0, 5\}$, $\{1, 4\}$, $\{2, 3\}$ of $T_2$
never lie in the same dependence class. -/
theorem entryTuple_exampleT2_ne_across {k : ℕ} (hk : 1 ≤ k) (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool) {a b : Fin 6}
    (hdiff : (a = 0 ∨ a = 5) ∧ (b = 1 ∨ b = 4 ∨ b = 2 ∨ b = 3) ∨
      (a = 2 ∨ a = 3) ∧ (b = 0 ∨ b = 5 ∨ b = 1 ∨ b = 4)) :
    entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) a ≠
      entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) b := by
  intro heq
  set T₂ := (stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)
  have hkey_eq : ∀ (r₁ r₂ : Fin k) (c₁ c₂ : Fin 4),
      (exampleT2Part k η₁ η₂).part (r₁, ⟨c₁.val, by omega⟩) =
        (exampleT2Part k η₁ η₂).part (r₂, ⟨c₂.val, by omega⟩) → c₁ = c₂ := by
    intro r₁ r₂ c₁ c₂ h
    rw [exampleT2Part_part_eq_iff] at h
    have hsnd := congrArg Prod.snd h
    have hc₁4 : c₁.val ≠ 4 := by omega
    have hc₁5 : c₁.val ≠ 5 := by omega
    have hc₂4 : c₂.val ≠ 4 := by omega
    have hc₂5 : c₂.val ≠ 5 := by omega
    simp only [exampleT2Key, hc₁4, hc₁5, hc₂4, hc₂5, ↓reduceDIte] at hsnd
    exact Fin.ext (by simpa using congrArg Fin.val hsnd)
  rcases hdiff with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h0 : ∃ s : Fin (2 * k),
        (entryTuple T₂ a s).1 = (exampleT2Part k η₁ η₂).part (⟨0, hk⟩, 0) := by
      rcases ha with rfl | rfl
      · refine ⟨((if ε 0 then swapPerm k else 1) * σ 0)⁻¹ ⟨0, by omega⟩, ?_⟩
        rw [entryTuple_eq_joinIdx, Function.comp_apply, quotient_adj, quotient_perm,
          stripHypergraph_adj, stripHypergraph_perm, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
          joinIdx_lt _ _ hk]
        simp [T₂, quotient_output, stripHypergraph_output]
      · refine ⟨((if ε 5 then swapPerm k else 1) * σ 5)⁻¹ ⟨0 + k, by omega⟩, ?_⟩
        rw [entryTuple_eq_joinIdx, Function.comp_apply, quotient_adj, quotient_perm,
          stripHypergraph_adj, stripHypergraph_perm, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
          joinIdx_ge _ _ hk]
        simp [T₂, quotient_input, stripHypergraph_input]
    obtain ⟨s, hs⟩ := h0
    obtain ⟨r, c, hrc, h14, h23, _⟩ := exampleT2_entryTuple_snd_mem η₁ η₂ σ ε b s
    have hsb := congrArg Subtype.val (congrFun heq s)
    rw [hs, hrc] at hsb
    have hc0 : (0 : Fin 4) = c := hkey_eq _ _ 0 c hsb
    subst hc0
    rcases hb with rfl | rfl | rfl | rfl <;> simp at h14 h23
  · have h3 : ∃ s : Fin (2 * k),
        (entryTuple T₂ a s).1 = (exampleT2Part k η₁ η₂).part (⟨0, hk⟩, 3) := by
      rcases ha with rfl | rfl
      · refine ⟨((if ε 2 then swapPerm k else 1) * σ 2)⁻¹ ⟨0 + k, by omega⟩, ?_⟩
        rw [entryTuple_eq_joinIdx, Function.comp_apply, quotient_adj, quotient_perm,
          stripHypergraph_adj, stripHypergraph_perm, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
          joinIdx_ge _ _ hk]
        simp [T₂, quotient_input, stripHypergraph_input]
      · refine ⟨((if ε 3 then swapPerm k else 1) * σ 3)⁻¹ ⟨0, by omega⟩, ?_⟩
        rw [entryTuple_eq_joinIdx, Function.comp_apply, quotient_adj, quotient_perm,
          stripHypergraph_adj, stripHypergraph_perm, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
          joinIdx_lt _ _ hk]
        simp [T₂, quotient_output, stripHypergraph_output]
    obtain ⟨s, hs⟩ := h3
    obtain ⟨r, c, hrc, h14, _, h05⟩ := exampleT2_entryTuple_snd_mem η₁ η₂ σ ε b s
    have hsb := congrArg Subtype.val (congrFun heq s)
    rw [hs, hrc] at hsb
    have hc3 : (3 : Fin 4) = c := hkey_eq _ _ 3 c hsb
    subst hc3
    rcases hb with rfl | rfl | rfl | rfl <;> simp at h05 h14

private lemma exampleT2_ne_01 {k : ℕ} (hk : 1 ≤ k) (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool) :
    entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) 0 ≠
      entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) 1 :=
  entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩)

private lemma exampleT2_ne_02 {k : ℕ} (hk : 1 ≤ k) (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool) :
    entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) 0 ≠
      entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) 2 :=
  entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε (Or.inl ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩)

private lemma exampleT2_ne_12 {k : ℕ} (hk : 1 ≤ k) (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool) :
    entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) 1 ≠
      entryTuple ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) 2 :=
  (entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε
    (Or.inr ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩)).symm

private lemma exampleT2_depClasses_of_match {k : ℕ} (hk : 1 ≤ k) (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool)
    (hm : pairTwistMatch k (σ 2) (ε 2) (σ 3) (ε 3) η₁⁻¹ ∧
      ((if ε 1 then swapPerm k else 1) * σ 1 =
        permGluing η₂⁻¹ η₁⁻¹ * (if ε 4 then 1 else swapPerm k) * σ 4) ∧
      ((if ε 0 then swapPerm k else 1) * σ 0 =
        permGluing 1 η₂⁻¹ * (if ε 5 then 1 else swapPerm k) * σ 5)) :
    let T₂ := (stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)
    entryTuple T₂ 0 ≠ entryTuple T₂ 1 ∧ entryTuple T₂ 0 ≠ entryTuple T₂ 2 ∧
      entryTuple T₂ 1 ≠ entryTuple T₂ 2 ∧
      depClasses T₂ = {entryTuple T₂ 0, entryTuple T₂ 1, entryTuple T₂ 2} ∧
      depClassEdges T₂ (entryTuple T₂ 0) = {0, 5} ∧
      depClassEdges T₂ (entryTuple T₂ 1) = {1, 4} ∧
      depClassEdges T₂ (entryTuple T₂ 2) = {2, 3} := by
  set T₂ := (stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)
  have h23 := (entryTuple_exampleT2_pair23_iff k η₁ η₂ σ ε).2 hm.1
  have h14 := (entryTuple_exampleT2_pair14_iff k η₁ η₂ σ ε).2 hm.2.1
  have h05 := (entryTuple_exampleT2_pair05_iff k η₁ η₂ σ ε).2 hm.2.2
  have h01 := exampleT2_ne_01 hk η₁ η₂ σ ε
  have h02 := exampleT2_ne_02 hk η₁ η₂ σ ε
  have h12 := exampleT2_ne_12 hk η₁ η₂ σ ε
  refine ⟨h01, h02, h12, ?_, ?_, ?_, ?_⟩
  · ext cls; simp only [mem_depClasses_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨e, he⟩ ↦ ?_, fun h ↦ ?_⟩
    · fin_cases e <;> [exact Or.inl he.symm; exact Or.inr (Or.inl he.symm);
        exact Or.inr (Or.inr he.symm); exact Or.inr (Or.inr (h23.trans he).symm);
        exact Or.inr (Or.inl (h14.trans he).symm); exact Or.inl (h05.trans he).symm]
    · rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · ext e; simp only [mem_depClassEdges_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases e
    · simp
    · exact iff_of_false h01.symm (by decide)
    · exact iff_of_false h02.symm (by decide)
    · exact iff_of_false (entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε
        (Or.inl ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩)).symm (by decide)
    · exact iff_of_false (entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε
        (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)).symm (by decide)
    · exact iff_of_true h05.symm (by decide)
  · ext e; simp only [mem_depClassEdges_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases e
    · exact iff_of_false h01 (by decide)
    · simp
    · exact iff_of_false h12.symm (by decide)
    · exact iff_of_false (entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε
        (Or.inr ⟨Or.inr rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) (by decide)
    · exact iff_of_true h14.symm (by decide)
    · exact iff_of_false (entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε
        (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩)) (by decide)
  · ext e; simp only [mem_depClassEdges_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases e
    · exact iff_of_false h02 (by decide)
    · exact iff_of_false h12 (by decide)
    · simp
    · exact iff_of_true h23.symm (by decide)
    · exact iff_of_false (entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε
        (Or.inr ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩)).symm (by decide)
    · exact iff_of_false (entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε
        (Or.inr ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)).symm (by decide)

private lemma exampleT2_card_one_of_not_match {k : ℕ} (hk : 1 ≤ k) (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool)
    (hm : ¬ (pairTwistMatch k (σ 2) (ε 2) (σ 3) (ε 3) η₁⁻¹ ∧
      ((if ε 1 then swapPerm k else 1) * σ 1 =
        permGluing η₂⁻¹ η₁⁻¹ * (if ε 4 then 1 else swapPerm k) * σ 4) ∧
      ((if ε 0 then swapPerm k else 1) * σ 0 =
        permGluing 1 η₂⁻¹ * (if ε 5 then 1 else swapPerm k) * σ 5))) :
    let T₂ := (stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)
    ∃ cls ∈ depClasses T₂, (depClassEdges T₂ cls).card = 1 := by
  set T₂ := (stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)
  by_cases hn23 : ¬ pairTwistMatch k (σ 2) (ε 2) (σ 3) (ε 3) η₁⁻¹
  · refine ⟨entryTuple T₂ 2, (mem_depClasses_iff T₂ _).2 ⟨2, rfl⟩, ?_⟩
    have he2 : depClassEdges T₂ (entryTuple T₂ 2) = {2} := by
      ext e; simp only [mem_depClassEdges_iff, Finset.mem_singleton]
      fin_cases e
      · exact iff_of_false (exampleT2_ne_02 hk η₁ η₂ σ ε) (by decide)
      · exact iff_of_false (exampleT2_ne_12 hk η₁ η₂ σ ε) (by decide)
      · simp
      · exact iff_of_false
          (fun h ↦ hn23 ((entryTuple_exampleT2_pair23_iff k η₁ η₂ σ ε).1 h.symm)) (by decide)
      · exact iff_of_false (entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε
          (Or.inr ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩)).symm (by decide)
      · exact iff_of_false (entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε
          (Or.inr ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)).symm (by decide)
    rw [he2, Finset.card_singleton]
  · push Not at hn23
    by_cases hn14 : ¬ ((if ε 1 then swapPerm k else 1) * σ 1 =
        permGluing η₂⁻¹ η₁⁻¹ * (if ε 4 then 1 else swapPerm k) * σ 4)
    · refine ⟨entryTuple T₂ 1, (mem_depClasses_iff T₂ _).2 ⟨1, rfl⟩, ?_⟩
      have he1 : depClassEdges T₂ (entryTuple T₂ 1) = {1} := by
        ext e; simp only [mem_depClassEdges_iff, Finset.mem_singleton]
        fin_cases e
        · exact iff_of_false (exampleT2_ne_01 hk η₁ η₂ σ ε) (by decide)
        · simp
        · exact iff_of_false (exampleT2_ne_12 hk η₁ η₂ σ ε).symm (by decide)
        · exact iff_of_false (entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε
            (Or.inr ⟨Or.inr rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) (by decide)
        · exact iff_of_false
            (fun h ↦ hn14 ((entryTuple_exampleT2_pair14_iff k η₁ η₂ σ ε).1 h.symm)) (by decide)
        · exact iff_of_false (entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε
            (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩)) (by decide)
      rw [he1, Finset.card_singleton]
    · push Not at hn14
      have hn05 : ¬ ((if ε 0 then swapPerm k else 1) * σ 0 =
          permGluing 1 η₂⁻¹ * (if ε 5 then 1 else swapPerm k) * σ 5) :=
        fun h ↦ hm ⟨hn23, hn14, h⟩
      refine ⟨entryTuple T₂ 0, (mem_depClasses_iff T₂ _).2 ⟨0, rfl⟩, ?_⟩
      have he0 : depClassEdges T₂ (entryTuple T₂ 0) = {0} := by
        ext e; simp only [mem_depClassEdges_iff, Finset.mem_singleton]
        fin_cases e
        · simp
        · exact iff_of_false (exampleT2_ne_01 hk η₁ η₂ σ ε).symm (by decide)
        · exact iff_of_false (exampleT2_ne_02 hk η₁ η₂ σ ε).symm (by decide)
        · exact iff_of_false (entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε
            (Or.inl ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩)).symm (by decide)
        · exact iff_of_false (entryTuple_exampleT2_ne_across hk η₁ η₂ σ ε
            (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)).symm (by decide)
        · exact iff_of_false
            (fun h ↦ hn05 ((entryTuple_exampleT2_pair05_iff k η₁ η₂ σ ε).1 h.symm)) (by decide)
      rw [he0, Finset.card_singleton]

/-- Exact finite-$N$ formula for $\tau_N^0[T_2]$ (`\label{Sec:ExampleTwist}`,
repaired from `tensor-hyper.tex:1049-1050`). -/
theorem tauZero_exampleT2_eq {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool) (N : ℕ) :
    tauZero (μ N) N k ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) (M N) =
      if hN : 0 < N then
        if pairTwistMatch k (σ 2) (ε 2) (σ 3) (ε 3) η₁⁻¹ ∧
            ((if ε 1 then swapPerm k else 1) * σ 1 =
              permGluing η₂⁻¹ η₁⁻¹ * (if ε 4 then 1 else swapPerm k) * σ 4) ∧
            ((if ε 0 then swapPerm k else 1) * σ 0 =
              permGluing 1 η₂⁻¹ * (if ε 5 then 1 else swapPerm k) * σ 5) then
          ((N : ℂ) ^ (4 * k))⁻¹ * (Nat.descFactorial N (4 * k) : ℂ) *
            ((N : ℂ) ^ k * ∫ ω,
              (if ε 2 then star (M N ω (fun _ ↦ ⟨0, hN⟩)) else M N ω (fun _ ↦ ⟨0, hN⟩)) *
                (if ε 3 then star (M N ω (fun _ ↦ ⟨0, hN⟩)) else M N ω (fun _ ↦ ⟨0, hN⟩)) ∂(μ N)) *
            ((N : ℂ) ^ k * ∫ ω,
              (if ε 1 then star (M N ω (fun _ ↦ ⟨0, hN⟩)) else M N ω (fun _ ↦ ⟨0, hN⟩)) *
                (if ε 4 then star (M N ω (fun _ ↦ ⟨0, hN⟩)) else M N ω (fun _ ↦ ⟨0, hN⟩)) ∂(μ N)) *
            ((N : ℂ) ^ k * ∫ ω,
              (if ε 0 then star (M N ω (fun _ ↦ ⟨0, hN⟩)) else M N ω (fun _ ↦ ⟨0, hN⟩)) *
                (if ε 5 then star (M N ω (fun _ ↦ ⟨0, hN⟩)) else M N ω (fun _ ↦ ⟨0, hN⟩)) ∂(μ N))
        else 0
      else 0 := by
  set T₂ := (stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)
  have : Nonempty (Fin k × Fin 6) := ⟨(⟨0, hk⟩, 0)⟩
  have : Nonempty (exampleT2Part k η₁ η₂).parts :=
    ⟨⟨(exampleT2Part k η₁ η₂).part (⟨0, hk⟩, 0),
      (exampleT2Part k η₁ η₂).part_mem.2 (Finset.mem_univ _)⟩⟩
  by_cases hN : 0 < N
  · simp only [hN, ↓reduceDIte]
    by_cases hm : pairTwistMatch k (σ 2) (ε 2) (σ 3) (ε 3) η₁⁻¹ ∧
        ((if ε 1 then swapPerm k else 1) * σ 1 =
          permGluing η₂⁻¹ η₁⁻¹ * (if ε 4 then 1 else swapPerm k) * σ 4) ∧
        ((if ε 0 then swapPerm k else 1) * σ 0 =
          permGluing 1 η₂⁻¹ * (if ε 5 then 1 else swapPerm k) * σ 5)
    · simp only [hm.1, hm.2.1, hm.2.2, and_self, ↓reduceIte]
      obtain ⟨h01, h02, h12, hdeps, he0, he1, he2⟩ := exampleT2_depClasses_of_match hk η₁ η₂ σ ε hm
      have hnot0 : entryTuple T₂ 0 ∉ ({entryTuple T₂ 1, entryTuple T₂ 2} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
      have hcard3 : (depClasses T₂).card = 3 := by
        rw [hdeps, Finset.card_insert_of_notMem hnot0, Finset.card_pair h12]
      rw [tauZero_quotient_eq_hypergraphWeight hM _ (exampleT2Part k η₁ η₂) N,
        exampleT2Part_card, hypergraphWeight_pos _ hN, hcard3, hdeps,
        Finset.prod_insert hnot0, Finset.prod_pair h12,
        pair_depClass_weight_eq (μ N) hN k T₂ (M N) (entryTuple T₂ 0) 0 5 (by decide) he0,
        pair_depClass_weight_eq (μ N) hN k T₂ (M N) (entryTuple T₂ 1) 1 4 (by decide) he1,
        pair_depClass_weight_eq (μ N) hN k T₂ (M N) (entryTuple T₂ 2) 2 3 (by decide) he2]
      have hadj : ∀ e, T₂.adj e = ε e := fun e ↦ by simp [T₂]
      simp only [hadj]; ring
    · simp only [hm, ↓reduceIte]
      exact tauZero_eq_zero_of_card_one hM T₂
        (exampleT2_card_one_of_not_match hk η₁ η₂ σ ε hm) N
  · have hN0 : N = 0 := by omega
    subst hN0
    simp only [lt_irrefl, ↓reduceDIte]
    rw [tauZero_quotient_eq_hypergraphWeight hM _ (exampleT2Part k η₁ η₂) 0, hypergraphWeight_zero,
      mul_zero]

/-- Convergence of $\tau_N^0[T_2]$ to the product of the three twisted covariance limits
(repaired from `tensor-hyper.tex:1052-1056`). -/
theorem tendsto_tauZero_exampleT2 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool) :
    Tendsto (fun N ↦
        tauZero (μ N) N k ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) (M N))
      atTop
      (𝓝 ((if pairTwistMatch k (σ 2) (ε 2) (σ 3) (ε 3) η₁⁻¹ then
            if ε 2 = ε 3 then (if ε 2 then star c' else c') else (c : ℂ) else 0) *
          (if (if ε 1 then swapPerm k else 1) * σ 1 =
              permGluing η₂⁻¹ η₁⁻¹ * (if ε 4 then 1 else swapPerm k) * σ 4 then
            if ε 1 = ε 4 then (if ε 1 then star c' else c') else (c : ℂ) else 0) *
          (if (if ε 0 then swapPerm k else 1) * σ 0 =
              permGluing 1 η₂⁻¹ * (if ε 5 then 1 else swapPerm k) * σ 5 then
            if ε 0 = ε 5 then (if ε 0 then star c' else c') else (c : ℂ) else 0))) := by
  set T₂ := (stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)
  have : Nonempty (Fin k × Fin 6) := ⟨(⟨0, hk⟩, 0)⟩
  have : Nonempty (exampleT2Part k η₁ η₂).parts :=
    ⟨⟨(exampleT2Part k η₁ η₂).part (⟨0, hk⟩, 0),
      (exampleT2Part k η₁ η₂).part_mem.2 (Finset.mem_univ _)⟩⟩
  by_cases hm : pairTwistMatch k (σ 2) (ε 2) (σ 3) (ε 3) η₁⁻¹ ∧
      ((if ε 1 then swapPerm k else 1) * σ 1 =
        permGluing η₂⁻¹ η₁⁻¹ * (if ε 4 then 1 else swapPerm k) * σ 4) ∧
      ((if ε 0 then swapPerm k else 1) * σ 0 =
        permGluing 1 η₂⁻¹ * (if ε 5 then 1 else swapPerm k) * σ 5)
  · simp only [hm.1, hm.2.1, hm.2.2, ↓reduceIte]
    obtain ⟨h01, h02, h12, hdeps, he0, he1, he2⟩ := exampleT2_depClasses_of_match hk η₁ η₂ σ ε hm
    have hnot0 : entryTuple T₂ 0 ∉ ({entryTuple T₂ 1, entryTuple T₂ 2} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
    have hcard3 : (depClasses T₂).card = 3 := by
      rw [hdeps, Finset.card_insert_of_notMem hnot0, Finset.card_pair h12]
    have hexp : -(k : ℤ) - (k : ℤ) * (depClasses T₂).card +
        (Fintype.card (exampleT2Part k η₁ η₂).parts : ℤ) = 0 := by
      rw [hcard3, Fintype.card_coe, exampleT2Part_card]; omega
    have hlim := tendsto_tauZero_of_exponent_eq hM T₂ hexp
    have hwl : hypergraphWeightLimit T₂ c c' =
        (if ε 2 = ε 3 then (if ε 2 then star c' else c') else (c : ℂ)) *
          (if ε 1 = ε 4 then (if ε 1 then star c' else c') else (c : ℂ)) *
          (if ε 0 = ε 5 then (if ε 0 then star c' else c') else (c : ℂ)) := by
      have hadj : ∀ e, T₂.adj e = ε e := fun e ↦ by simp [T₂]
      rw [hypergraphWeightLimit_def, hdeps, Finset.prod_insert hnot0, Finset.prod_pair h12,
        pair_depClass_factor_eq T₂ c c' (entryTuple T₂ 0) 0 5 (by decide) he0,
        pair_depClass_factor_eq T₂ c c' (entryTuple T₂ 1) 1 4 (by decide) he1,
        pair_depClass_factor_eq T₂ c c' (entryTuple T₂ 2) 2 3 (by decide) he2]
      simp only [hadj]; ring
    rwa [hwl] at hlim
  · have hzero : ∀ N : ℕ, tauZero (μ N) N k T₂ (M N) = 0 := fun N ↦
      tauZero_eq_zero_of_card_one hM T₂ (exampleT2_card_one_of_not_match hk η₁ η₂ σ ε hm) N
    have hrhs : (if pairTwistMatch k (σ 2) (ε 2) (σ 3) (ε 3) η₁⁻¹ then
          if ε 2 = ε 3 then (if ε 2 then star c' else c') else (c : ℂ) else 0) *
        (if (if ε 1 then swapPerm k else 1) * σ 1 =
            permGluing η₂⁻¹ η₁⁻¹ * (if ε 4 then 1 else swapPerm k) * σ 4 then
          if ε 1 = ε 4 then (if ε 1 then star c' else c') else (c : ℂ) else 0) *
        (if (if ε 0 then swapPerm k else 1) * σ 0 =
            permGluing 1 η₂⁻¹ * (if ε 5 then 1 else swapPerm k) * σ 5 then
          if ε 0 = ε 5 then (if ε 0 then star c' else c') else (c : ℂ) else 0) = 0 := by
      by_cases h1 : pairTwistMatch k (σ 2) (ε 2) (σ 3) (ε 3) η₁⁻¹
      · by_cases h2 : (if ε 1 then swapPerm k else 1) * σ 1 =
            permGluing η₂⁻¹ η₁⁻¹ * (if ε 4 then 1 else swapPerm k) * σ 4
        · have h3 : ¬ ((if ε 0 then swapPerm k else 1) * σ 0 =
              permGluing 1 η₂⁻¹ * (if ε 5 then 1 else swapPerm k) * σ 5) :=
            fun h3 ↦ hm ⟨h1, h2, h3⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero, zero_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul, zero_mul]
    rw [hrhs]; simp_rw [hzero]; exact tendsto_const_nhds

/-- Asymptotic comparison of $\tau_N^0[T_2]$ with the product of the three twisted scalar
covariances (repaired from `tensor-hyper.tex:1054-1055`). -/
theorem tendsto_tauZero_exampleT2_sub_prod_phiN {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (η₁ η₂ : Equiv.Perm (Fin k))
    (σ : Fin 6 → Equiv.Perm (Fin (2 * k))) (ε : Fin 6 → Bool) :
    Tendsto (fun N ↦
        tauZero (μ N) N k ((stripHypergraph k 6 σ ε).quotient (exampleT2Part k η₁ η₂)) (M N) -
          phiN (μ N) N k (fun ω ↦
            (if ε 2 then (flattening (M N ω) (σ 2))ᴴ else flattening (M N ω) (σ 2)) *
              (permMatrix N k 1 *
                (if ε 3 then (flattening (M N ω) (σ 3))ᴴ else flattening (M N ω) (σ 3)) *
                (permMatrix N k η₁⁻¹)ᴴ)) *
          phiN (μ N) N k (fun ω ↦
            (if ε 1 then (flattening (M N ω) (σ 1))ᴴ else flattening (M N ω) (σ 1)) *
              (permMatrix N k η₁⁻¹ *
                (if ε 4 then (flattening (M N ω) (σ 4))ᴴ else flattening (M N ω) (σ 4)) *
                (permMatrix N k η₂⁻¹)ᴴ)) *
          phiN (μ N) N k (fun ω ↦
            (if ε 0 then (flattening (M N ω) (σ 0))ᴴ else flattening (M N ω) (σ 0)) *
              (permMatrix N k η₂⁻¹ *
                (if ε 5 then (flattening (M N ω) (σ 5))ᴴ else flattening (M N ω) (σ 5)) *
                (permMatrix N k 1)ᴴ)))
      atTop (𝓝 0) := by
  have h0 := tendsto_tauZero_exampleT2 hk hM η₁ η₂ σ ε
  have h1 := tendsto_phiN_flat_mul_perm_flat hM (σ 2) (σ 3) (ε 2) (ε 3) 1 η₁⁻¹
  have h2 := tendsto_phiN_flat_mul_perm_flat hM (σ 1) (σ 4) (ε 1) (ε 4) η₁⁻¹ η₂⁻¹
  have h3 := tendsto_phiN_flat_mul_perm_flat hM (σ 0) (σ 5) (ε 0) (ε 5) η₂⁻¹ 1
  simp only [pairTwistMatch_iff] at h0
  simpa [sub_self] using h0.sub ((h1.mul h2).mul h3)

/-- Source-erratum counterexample for `tensor-hyper.tex:1037-1055`: for $k = 3$, the transposition
$\eta_1 = (0\,1)$ (exchanging 1 and 2), and the $3$-cycle $\eta_2 = (0\,2\,1)$ (the 1-based cycle
$(1, 3, 2)$), `exampleT2Part` realizes both vertex identifications of Section 5.3, yet:
1. No pair $(\mu_1, \mu_2) \in \mathfrak{S}_3^2$ simultaneously matches the paper's twist system
   $(\mu_1 \sqcup 1)$, $(\mu_2 \sqcup \mu_1^{-1})$, $(1 \sqcup \mu_2^{-1})$ (even after dropping
   the extraneous $\tau^{\varepsilon_6}$ factor at line 1039).
2. With the extraneous $\tau^{\varepsilon_6}$ factor at `(ε 0, ε 5) = (false, true)` (`(1, *)`),
   the $\{0, 5\}$-relation fails for every $\mu_2 \in \mathfrak{S}_3$. -/
theorem exampleT2_source_twist_counterexample :
    let η₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let η₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 2 1
    (∀ r : Fin 3,
      (exampleT2Part 3 η₁ η₂).part (r, 2) = (exampleT2Part 3 η₁ η₂).part (η₁ r, 4) ∧
      (exampleT2Part 3 η₁ η₂).part (r, 1) = (exampleT2Part 3 η₁ η₂).part (η₂ r, 5)) ∧
    (¬ ∃ μ₁ μ₂ : Equiv.Perm (Fin 3),
      ∀ (σ : Fin 6 → Equiv.Perm (Fin (2 * 3))) (ε : Fin 6 → Bool),
        let T₂ := (stripHypergraph 3 6 σ ε).quotient (exampleT2Part 3 η₁ η₂)
        (entryTuple T₂ 2 = entryTuple T₂ 3 ↔
          (if ε 2 then swapPerm 3 else 1) * σ 2 =
            permGluing μ₁ 1 * (if ε 3 then 1 else swapPerm 3) * σ 3) ∧
        (entryTuple T₂ 1 = entryTuple T₂ 4 ↔
          (if ε 1 then swapPerm 3 else 1) * σ 1 =
            permGluing μ₂ μ₁⁻¹ * (if ε 4 then 1 else swapPerm 3) * σ 4) ∧
        (entryTuple T₂ 0 = entryTuple T₂ 5 ↔
          (if ε 0 then swapPerm 3 else 1) * σ 0 =
            permGluing 1 μ₂⁻¹ * (if ε 5 then 1 else swapPerm 3) * σ 5)) ∧
    (∀ μ₂ : Equiv.Perm (Fin 3),
      let σ : Fin 6 → Equiv.Perm (Fin (2 * 3)) :=
        ![permGluing 1 η₂⁻¹, permGluing η₂⁻¹ η₁⁻¹, permGluing η₁⁻¹ 1, 1, 1, 1]
      let ε : Fin 6 → Bool := ![false, false, false, true, true, true]
      entryTuple ((stripHypergraph 3 6 σ ε).quotient (exampleT2Part 3 η₁ η₂)) 0 =
          entryTuple ((stripHypergraph 3 6 σ ε).quotient (exampleT2Part 3 η₁ η₂)) 5 ∧
        (if ε 0 then swapPerm 3 else 1) * σ 0 ≠
          permGluing 1 μ₂⁻¹ * swapPerm 3 * (if ε 5 then 1 else swapPerm 3) * σ 5) := by
  intro η₁ η₂
  refine ⟨fun r ↦ ⟨exampleT2Part_output2_eq_input3 3 η₁ η₂ r,
      exampleT2Part_output1_eq_input4 3 η₁ η₂ r⟩, ?_, fun μ₂ ↦ ?_⟩
  · rintro ⟨μ₁, μ₂, h⟩
    let σ : Fin 6 → Equiv.Perm (Fin (2 * 3)) :=
      ![permGluing 1 η₂⁻¹, permGluing η₂⁻¹ η₁⁻¹, permGluing η₁⁻¹ 1, 1, 1, 1]
    let ε : Fin 6 → Bool := ![false, false, false, true, true, true]
    have h14 := (h σ ε).2.1
    rw [entryTuple_exampleT2_pair14_iff] at h14
    have h14_true : (if ε 1 then swapPerm 3 else 1) * σ 1 =
        permGluing η₂⁻¹ η₁⁻¹ * (if ε 4 then 1 else swapPerm 3) * σ 4 := by
      simp [σ, ε]
    have h14_rhs := h14.1 h14_true
    simp only [σ, ε, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte,
      one_mul, mul_one] at h14_rhs
    have hμ₂ : η₂⁻¹ = μ₂ := congrArg Prod.fst <|
      @permGluingHom_injective 3 (η₂⁻¹, η₁⁻¹) (μ₂, μ₁⁻¹) <| by
        rw [permGluingHom_apply, permGluingHom_apply]; exact h14_rhs
    have h05 := (h σ ε).2.2
    rw [entryTuple_exampleT2_pair05_iff] at h05
    have h05_true : (if ε 0 then swapPerm 3 else 1) * σ 0 =
        permGluing 1 η₂⁻¹ * (if ε 5 then 1 else swapPerm 3) * σ 5 := by
      simp [σ, ε]
    have h05_rhs := h05.1 h05_true
    simp only [σ, ε, Matrix.cons_val_zero, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte,
      one_mul, mul_one] at h05_rhs
    have hμ₂inv : η₂⁻¹ = μ₂⁻¹ := congrArg Prod.snd <|
      @permGluingHom_injective 3 (1, η₂⁻¹) (1, μ₂⁻¹) <| by
        rw [permGluingHom_apply, permGluingHom_apply]; exact h05_rhs
    have hcyc : η₂⁻¹ 0 = η₂ 0 := by
      calc
        η₂⁻¹ 0 = μ₂⁻¹ 0 := by rw [← hμ₂inv]
        _ = (η₂⁻¹)⁻¹ 0 := by rw [← hμ₂]
        _ = η₂ 0 := by simp
    revert hcyc; decide
  · intro σ ε
    refine ⟨(entryTuple_exampleT2_pair05_iff 3 η₁ η₂ σ ε).2 (by simp [σ, ε]), fun h ↦ ?_⟩
    simp only [σ, ε, Matrix.cons_val_zero, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte,
      one_mul, mul_one] at h
    have hval := congrArg (fun g : Equiv.Perm (Fin (2 * 3)) ↦ (g 0).val) h
    have hlhs : ((permGluing (1 : Equiv.Perm (Fin 3)) η₂⁻¹) 0).val = 0 := by
      change ((permGluing (1 : Equiv.Perm (Fin 3)) η₂⁻¹) ⟨0, by omega⟩).val = 0
      rw [permGluing_apply_lt _ _ (by omega : 0 < 3)]; simp
    have hrhs : 3 ≤ ((permGluing (1 : Equiv.Perm (Fin 3)) μ₂⁻¹ * swapPerm 3) 0).val := by
      rw [Equiv.Perm.mul_apply,
        show (0 : Fin 6) = ⟨0, by omega⟩ from rfl,
        swapPerm_apply_lt (by omega : 0 < 3),
        permGluing_apply_ge _ _ (by omega : 0 < 3)]
      exact Nat.le_add_left 3 _
    omega

end TwistedExampleT2

end Papers.arxiv_2307_11439
