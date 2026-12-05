module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zanyar A. Ameen, Baravan A. Asaad, and Ramadhan A Mohammed, "Methods of generating soft topologies
and soft separation axioms", arXiv:2302.05691, https://arxiv.org/abs/2302.05691. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_05691/README.md. -/

public import Papers.arxiv_2302_05691.Examples
public import Papers.arxiv_2302_05691.Separation

/-!
# Source Discrepancy Witnesses and Repaired Statements

This module records formal discrepancy witnesses and repaired statements for
Zanyar A. Ameen, Baravan A. Asaad, and Ramadhan A Mohammed,
*Methods of generating soft topologies and soft separation axioms* (`arXiv:2302.05691`,
`main.tex`):

1. **Example 5.3 (line 329)**: The listed 17th soft set
   $(H_{10}, E) = \{(e_1, \{x_1\}), (e_2, \{x_2\})\}$ (`ex1H10`) is not soft open in
   `formula1 ex1Tau` (`ex1_H10_notMem_formula1`), because $\{x_2\} \notin \Sigma_{e_2}$, so the
   printed 17-element enumeration does not equal the true Formula 1 topology
   (`ex1_printed_enumeration_ne`). The true Formula 1 topology has cardinality
   $|\Sigma_{e_1}| \cdot |\Sigma_{e_2}| = 4 \cdot 4 = 16$ (`ex1_formula1_card_eq_16`), and the
   repaired 16-element topology still witnesses soft $T_0$ without crisp $T_0$ slices
   (`ex1_repaired_statement`).
2. **Proof of Corollary 5.10 (lines 400--402)**: The proof cites Lemma 3.3
   ($\Sigma \widetilde{\subseteq} \mathcal{T}(\mathbf{\Sigma})$) and Theorem 5.9
   (soft regularity of $\mathcal{T}(\mathbf{\Sigma})$ implies crisp regularity of $\Sigma_e$),
   which would require soft regularity to be preserved when passing to the finer associated soft
   topology $\mathcal{T}(\mathbf{\Sigma}) = \mathrm{associated}\,\Sigma$. The trivial soft space
   `indiscrete Unit Bool` is soft regular and satisfies
   `indiscrete Unit Bool ⊆ associated (indiscrete Unit Bool)`, yet
   `associated (indiscrete Unit Bool)` fails soft regularity
   (`corthm4_proof_step_counterexample`). The statement of Corollary 5.10 itself holds
   and follows directly from Min's constant-slice theorem (`corthm4_repaired_via_constantness`).
3. **Converse of Theorem 5.2 in the Conclusion (line 480)**: The prose remark
   claims *"The converse is also true for $T_0$"*, whereas `ex1Tau` from Example 5.3
   yields a soft $T_0$ topology `formula1 ex1Tau` whose crisp slices both fail $T_0$
   (`thm1_converse_false`).

## Main declarations

- `Papers.arxiv_2302_05691.ex1_H10_notMem_formula1`: formal witness that `ex1H10` is not soft
  open in `formula1 ex1Tau`.
- `Papers.arxiv_2302_05691.ex1_formula1_card_eq_16`: cardinality proof that `formula1 ex1Tau`
  has exact size `16`, via an explicit equivalence with `Fin 4 × Fin 4`.
- `Papers.arxiv_2302_05691.ex1_repaired_statement`: repaired 16-element statement of Example 5.3.
- `Papers.arxiv_2302_05691.ex1_printed_enumeration_ne`: inequality showing that the printed
  17-element set in Example 5.3 differs from `{F | (formula1 ex1Tau).IsSoftOpen F}`.
- `Papers.arxiv_2302_05691.corthm4_proof_step_counterexample`: counterexample on
  `indiscrete Unit Bool` showing that soft regularity is not preserved under passing to
  `associated`.
- `Papers.arxiv_2302_05691.corthm4_repaired_via_constantness`: direct proof of Corollary 5.10
  via Min's constant-slice theorem (`regularSpace_crispTopology_of_softRegular`).
- `Papers.arxiv_2302_05691.thm1_converse_false`: disproof of the converse of Theorem 5.2
  claimed in the Conclusion (line 480).

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.05691`):

- Example 5.3 (lines 312--337, especially line 315 and line 329):
  `ex1_H10_notMem_formula1`, `ex1_formula1_card_eq_16`, `ex1_repaired_statement`,
  `ex1_printed_enumeration_ne`.
- Corollary 5.10 (lines 397--402, proof lines 400--402):
  `corthm4_proof_step_counterexample`, `corthm4_repaired_via_constantness`.
- Conclusion (line 480):
  `thm1_converse_false`.
-/

@[expose] public section

namespace Papers.arxiv_2302_05691

open SoftTopologicalSpace

open scoped Topology

section Example1Discrepancy

/-- The soft set `ex1H10` ($\{(e_1, \{x_1\}), (e_2, \{x_2\})\}$) is not soft open in
`formula1 ex1Tau`, because `{1}` is not open in `ex1Tau true`. -/
theorem ex1_H10_notMem_formula1 : ¬ (formula1 ex1Tau).IsSoftOpen ex1H10 := by
  intro hopen
  have htrue : IsOpen[ex1Tau true] (ex1H10 true) := isSoftOpen_formula1_iff.mp hopen true
  rw [ex1H10_apply, isOpen_ex1Tau_true_iff] at htrue
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htrue
  rcases htrue with h | h | h | h
  · have h1 : (1 : Fin 3) ∈ (∅ : Set (Fin 3)) := h ▸ Set.mem_singleton (1 : Fin 3)
    exact h1
  · have h12 : (1 : Fin 3) = 2 := by
      have hmem : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := h ▸ Set.mem_singleton (1 : Fin 3)
      exact Set.mem_singleton_iff.mp hmem
    exact (by decide : (1 : Fin 3) ≠ 2) h12
  · have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) :=
      h.symm ▸ (by simp : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)))
    exact (by decide : (0 : Fin 3) ≠ 1) (Set.mem_singleton_iff.mp h0)
  · have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h.symm ▸ Set.mem_univ (0 : Fin 3)
    exact (by decide : (0 : Fin 3) ≠ 1) (Set.mem_singleton_iff.mp h0)

private noncomputable def ex1FalseToFin4 (U : Set (Fin 3)) : Fin 4 :=
  @ite _ (U = ∅) (Classical.propDecidable _) 0 <|
    @ite _ (U = {0}) (Classical.propDecidable _) 1 <|
      @ite _ (U = {1, 2}) (Classical.propDecidable _) 2 3

private def fin4ToEx1False : Fin 4 → Set (Fin 3)
  | 0 => ∅
  | 1 => {0}
  | 2 => {1, 2}
  | 3 => Set.univ

private lemma fin4ToEx1False_mem (i : Fin 4) :
    fin4ToEx1False i ∈ ({∅, {0}, {1, 2}, Set.univ} : Set (Set (Fin 3))) := by
  fin_cases i <;> simp [fin4ToEx1False]

private lemma ex1FalseToFin4_fin4ToEx1False (i : Fin 4) :
    ex1FalseToFin4 (fin4ToEx1False i) = i := by
  fin_cases i <;> simp [ex1FalseToFin4, fin4ToEx1False, Set.ext_iff, Fin.forall_fin_succ]

private lemma fin4ToEx1False_ex1FalseToFin4 {U : Set (Fin 3)}
    (hU : U ∈ ({∅, {0}, {1, 2}, Set.univ} : Set (Set (Fin 3)))) :
    fin4ToEx1False (ex1FalseToFin4 U) = U := by
  rcases hU with rfl | rfl | rfl | rfl <;>
    simp [ex1FalseToFin4, fin4ToEx1False, Set.ext_iff, Fin.forall_fin_succ]

private noncomputable def ex1TrueToFin4 (V : Set (Fin 3)) : Fin 4 :=
  @ite _ (V = ∅) (Classical.propDecidable _) 0 <|
    @ite _ (V = {2}) (Classical.propDecidable _) 1 <|
      @ite _ (V = {0, 1}) (Classical.propDecidable _) 2 3

private def fin4ToEx1True : Fin 4 → Set (Fin 3)
  | 0 => ∅
  | 1 => {2}
  | 2 => {0, 1}
  | 3 => Set.univ

private lemma fin4ToEx1True_mem (i : Fin 4) :
    fin4ToEx1True i ∈ ({∅, {2}, {0, 1}, Set.univ} : Set (Set (Fin 3))) := by
  fin_cases i <;> simp [fin4ToEx1True]

private lemma ex1TrueToFin4_fin4ToEx1True (i : Fin 4) :
    ex1TrueToFin4 (fin4ToEx1True i) = i := by
  fin_cases i <;> simp [ex1TrueToFin4, fin4ToEx1True, Set.ext_iff, Fin.forall_fin_succ]

private lemma fin4ToEx1True_ex1TrueToFin4 {V : Set (Fin 3)}
    (hV : V ∈ ({∅, {2}, {0, 1}, Set.univ} : Set (Set (Fin 3)))) :
    fin4ToEx1True (ex1TrueToFin4 V) = V := by
  rcases hV with rfl | rfl | rfl | rfl <;>
    simp [ex1TrueToFin4, fin4ToEx1True, Set.ext_iff, Fin.forall_fin_succ]

private noncomputable def ex1OpenEquiv :
    {F : SoftSet (Fin 3) Bool // (formula1 ex1Tau).IsSoftOpen F} ≃ Fin 4 × Fin 4 where
  toFun F := (ex1FalseToFin4 (F.1 false), ex1TrueToFin4 (F.1 true))
  invFun p :=
    ⟨⟨fun e ↦ if !e then fin4ToEx1False p.1 else fin4ToEx1True p.2⟩,
      (ex1_formula1_slice_iff _).mpr ⟨fin4ToEx1False_mem p.1, fin4ToEx1True_mem p.2⟩⟩
  left_inv F := by
    obtain ⟨hf, ht⟩ := (ex1_formula1_slice_iff F.1).mp F.2
    refine Subtype.ext (SoftSet.ext fun e ↦ ?_)
    cases e
    · simpa using fin4ToEx1False_ex1FalseToFin4 hf
    · simpa using fin4ToEx1True_ex1TrueToFin4 ht
  right_inv p := Prod.ext (ex1FalseToFin4_fin4ToEx1False p.1) (ex1TrueToFin4_fin4ToEx1True p.2)

/-- The Formula 1 soft topology `formula1 ex1Tau` contains exactly `16` soft open sets. -/
theorem ex1_formula1_card_eq_16 :
    Nat.card {F : SoftSet (Fin 3) Bool // (formula1 ex1Tau).IsSoftOpen F} = 16 := by
  rw [Nat.card_congr ex1OpenEquiv, Nat.card_prod, Nat.card_fin]

/-- Repaired statement for the `ex1Tau` counterexample: the true `16`-element enumeration of
`formula1 ex1Tau`, failure of $T_0$ on both crisp slices `ex1Tau false` and `ex1Tau true`, and soft
$T_0$ separation of `formula1 ex1Tau`. -/
theorem ex1_repaired_statement :
    (∀ F : SoftSet (Fin 3) Bool,
      (formula1 ex1Tau).IsSoftOpen F ↔
        F ∈ ({∅,
          ⟨fun e ↦ if !e then Set.univ else ∅⟩,
          ⟨fun e ↦ if !e then {0} else ∅⟩,
          ⟨fun e ↦ if !e then {1, 2} else ∅⟩,
          ⟨fun e ↦ if !e then ∅ else Set.univ⟩,
          ⟨fun e ↦ if !e then {0} else Set.univ⟩,
          ⟨fun e ↦ if !e then {1, 2} else Set.univ⟩,
          ⟨fun e ↦ if !e then ∅ else {0, 1}⟩,
          ⟨fun e ↦ if !e then Set.univ else {0, 1}⟩,
          ⟨fun e ↦ if !e then {0} else {0, 1}⟩,
          ⟨fun e ↦ if !e then {1, 2} else {0, 1}⟩,
          ⟨fun e ↦ if !e then ∅ else {2}⟩,
          ⟨fun e ↦ if !e then Set.univ else {2}⟩,
          ⟨fun e ↦ if !e then {0} else {2}⟩,
          ⟨fun e ↦ if !e then {1, 2} else {2}⟩,
          SoftSet.univ} : Set (SoftSet (Fin 3) Bool))) ∧
      ¬ @T0Space (Fin 3) (ex1Tau false) ∧
      ¬ @T0Space (Fin 3) (ex1Tau true) ∧
      @SoftT0Space (Fin 3) Bool (formula1 ex1Tau) :=
  ⟨ex1_formula1_mem_iff, ex1_not_t0_false, ex1_not_t0_true, ex1_softT0Space⟩

/-- The printed 17-element set in Example 5.3 (which includes `ex1H10`) does not
equal `{F | (formula1 ex1Tau).IsSoftOpen F}`. -/
theorem ex1_printed_enumeration_ne :
    {F : SoftSet (Fin 3) Bool | (formula1 ex1Tau).IsSoftOpen F} ≠
      ({∅,
        ⟨fun e ↦ if !e then Set.univ else ∅⟩,
        ⟨fun e ↦ if !e then {0} else ∅⟩,
        ⟨fun e ↦ if !e then {1, 2} else ∅⟩,
        ⟨fun e ↦ if !e then ∅ else Set.univ⟩,
        ⟨fun e ↦ if !e then {0} else Set.univ⟩,
        ⟨fun e ↦ if !e then {1, 2} else Set.univ⟩,
        ⟨fun e ↦ if !e then ∅ else {0, 1}⟩,
        ⟨fun e ↦ if !e then Set.univ else {0, 1}⟩,
        ⟨fun e ↦ if !e then {0} else {0, 1}⟩,
        ex1H10,
        ⟨fun e ↦ if !e then {1, 2} else {0, 1}⟩,
        ⟨fun e ↦ if !e then ∅ else {2}⟩,
        ⟨fun e ↦ if !e then Set.univ else {2}⟩,
        ⟨fun e ↦ if !e then {0} else {2}⟩,
        ⟨fun e ↦ if !e then {1, 2} else {2}⟩,
        SoftSet.univ} : Set (SoftSet (Fin 3) Bool)) := by
  intro heq
  apply ex1_H10_notMem_formula1
  change ex1H10 ∈ {F : SoftSet (Fin 3) Bool | (formula1 ex1Tau).IsSoftOpen F}
  rw [heq]
  simp

end Example1Discrepancy

section CorThm4Discrepancy

/-- Passing to the associated finer soft topology does not preserve soft regularity:
`indiscrete Unit Bool` is soft regular and satisfies
`indiscrete Unit Bool ⊆ associated (indiscrete Unit Bool)`, yet `associated (indiscrete Unit Bool)`
is not soft regular. -/
theorem corthm4_proof_step_counterexample :
    @SoftRegularSpace Unit Bool (indiscrete Unit Bool) ∧
      indiscrete Unit Bool ⊆ associated (indiscrete Unit Bool) ∧
      ¬ @SoftRegularSpace Unit Bool (associated (indiscrete Unit Bool)) := by
  refine ⟨indiscrete_softRegularSpace Unit Bool, subset_associated (indiscrete Unit Bool), ?_⟩
  have hassoc : associated (indiscrete Unit Bool) = formula1 examRegUnitTau := by
    rw [associated_def]
    congr 1
    funext e
    rw [crispTopology_indiscrete, examRegUnitTau_apply]
  rw [hassoc]
  exact examRegUnit_not_softRegular

/-- Every crisp slice topology `τ.crispTopology e` of a soft regular space `τ` is regular,
proved directly via Min's constant-slice theorem without passing through `associated τ`. -/
theorem corthm4_repaired_via_constantness {X E : Type*} (τ : SoftTopologicalSpace X E)
    [hτ : @SoftRegularSpace X E τ] (e : E) : @RegularSpace X (τ.crispTopology e) :=
  @regularSpace_crispTopology_of_softRegular X E τ hτ e

end CorThm4Discrepancy

section ConclusionConverseDiscrepancy

/-- Contrary to the prose remark in the Conclusion (`main.tex`, line 480, *"The
converse is also true for $T_0$"*), the converse of Theorem 5.2 fails in general,
witnessed by `ex1Tau` from Example 5.3. -/
theorem thm1_converse_false :
    ¬ (∀ (X E : Type) (τ : E → TopologicalSpace X),
      @SoftT0Space X E (formula1 τ) → ∃ e : E, @T0Space X (τ e)) := by
  intro hconv
  obtain ⟨e, he⟩ := hconv (Fin 3) Bool ex1Tau ex1_softT0Space
  cases e
  · exact ex1_not_t0_false he
  · exact ex1_not_t0_true he

end ConclusionConverseDiscrepancy

end Papers.arxiv_2302_05691

end
