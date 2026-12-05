module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.TypeSpace.PrimeModel
public import PaperLib.ModelTheory.Stability.DefinableClosure
public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.AcyclicGraphs
public import Papers.arxiv_2309_00991.DistLangBridge
public import Papers.arxiv_2309_00991.QuantifierElimination

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Completeness, Prime Models, and $r \in \{0, 1\}$ Counterexamples (`arXiv:2309.00991v1`, §3.1)

Formalization of Corollary `\label{TrTinfty-complete}`, prime models, and `r = 0, 1`
counterexamples to `\label{def:Tr}` in Section 3.1 of Darío García & Melissa Robles,
*"Pseudofiniteness and measurability of the everywhere infinite forest"*, *J. Symbolic Logic*
(2025), DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`), verified under standard Lean axioms.
Strong minimality of $\mathcal{T}_r$ (Proposition 3.5) and $\omega$-stability of
$\mathcal{T}_\infty$ (Proposition 3.6) appear in `StrongMinimality.lean`.

## Main declarations

* `distFormulaMaxK`, `realize_qf_distLang_congr_of_edist_le`,
  `realize_qf_distLang_congr_of_edist_eq`, `distLang_isQF_empty_zero_const`
* `isComplete_T_infty`, `isComplete_T_infty_dist`, `isComplete_T_reg`, `isComplete_T_reg_dist`,
  `isComplete_T_reg_inf`, `isComplete_T_reg_inf_dist` (Corollary `\label{TrTinfty-complete}`)
* `isPrimeModel_gammaInftyGraph`, `isPrimeModel_gammaInftyGraph_dist`,
  `isPrimeModel_gammaRegGraph`, `isPrimeModel_gammaRegGraph_dist`,
  `isPrimeModel_gammaRegGraph_inf`, `isPrimeModel_gammaRegGraph_inf_dist`
* `counterexample_T_reg_zero_not_complete`, `counterexample_T_reg_zero_not_qe_dist`,
  `counterexample_T_reg_zero_not_stronglyMinimal`, `counterexample_T_reg_one_not_complete`,
  `counterexample_T_reg_one_not_qe_dist`, `counterexample_T_reg_one_not_stronglyMinimal`

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §3.1 (`L745–751`, `L782–784`).

## Formalization notes

* For the literal theory `T_reg r` / `T_reg_dist r` (`\label{def:Tr}`, `L745–751`), where the
  infinity scheme is commented out in the compiled TeX, completeness, quantifier elimination in
  `distLang`, and strong minimality fail for $r \in \{0, 1\}$, as witnessed here on $K_1$,
  $K_1 \sqcup K_1$, $K_2$, and $K_2 \sqcup K_2$; adjoining the infinity scheme (`T_reg_inf r`)
  repairs all three for every $r \in \mathbb{N}$, and for `2 ≤ r` every nonempty model already
  satisfies `T_reg_inf r`.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set

/-! ## Quantifier-Free `distLang` Congruence and Cutoff Bounds -/

/-- Maximum distance index `k` appearing in a `distLang`-bounded formula `φ`. -/
def distFormulaMaxK {α : Type*} : ∀ {n : ℕ}, distLang.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel (.dist k) _ => k
  | _, .imp f₁ f₂ => max (distFormulaMaxK f₁) (distFormulaMaxK f₂)
  | _, .all f => distFormulaMaxK f

private def distTermVar {β : Type*} : distLang.Term β → β
  | .var x => x
  | .func f _ => Empty.elim f

private lemma realize_distTermVar {M : Type*} [distLang.Structure M] {β : Type*}
    (v : β → M) (t : distLang.Term β) :
    Term.realize v t = v (distTermVar t) := by
  cases t with
  | var _ => rfl
  | func f _ => exact Empty.elim f

/-- Any two simple graphs whose points agree on `edist = k` for all `k ≤ distFormulaMaxK ψ`
agree on the truth value of a quantifier-free `distLang`-bounded formula `ψ`. -/
theorem realize_qf_distLang_congr_of_edist_le {α : Type*} {n : ℕ} {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (ψ : distLang.BoundedFormula α n) (hψ : ψ.IsQF)
    {v : α → V} {xs : Fin n → V} {v' : α → W} {xs' : Fin n → W}
    (hed : ∀ x y : α ⊕ Fin n, ∀ k ≤ distFormulaMaxK ψ,
      G.edist (Sum.elim v xs x) (Sum.elim v xs y) = k ↔
        H.edist (Sum.elim v' xs' x) (Sum.elim v' xs' y) = k) :
    @BoundedFormula.Realize distLang V (distStructure G) α n ψ v xs ↔
      @BoundedFormula.Realize distLang W (distStructure H) α n ψ v' xs' := by
  let _ : distLang.Structure V := distStructure G
  let _ : distLang.Structure W := distStructure H
  induction hψ with
  | falsum => exact Iff.rfl
  | of_isAtomic hAt =>
    cases hAt with
    | equal t₁ t₂ =>
      simp only [BoundedFormula.realize_bdEqual, realize_distTermVar]
      have h0 := hed (distTermVar t₁) (distTermVar t₂) 0 (Nat.zero_le _)
      simpa [SimpleGraph.edist_eq_zero_iff] using h0
    | @rel _ R ts =>
      simp only [BoundedFormula.realize_rel, realize_distTermVar]
      cases R with
      | dist k =>
        rw [relMap_distStructure, relMap_distStructure]
        exact hed (distTermVar (ts 0)) (distTermVar (ts 1)) k le_rfl
  | imp h₁ h₂ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_imp]
    refine imp_congr (ih₁ fun x y k hk ↦ hed x y k (hk.trans (le_max_left _ _)))
      (ih₂ fun x y k hk ↦ hed x y k (hk.trans (le_max_right _ _)))

/-- Exact pairwise `edist` equality transfers any quantifier-free `distLang`-bounded formula
between `distStructure G` and `distStructure H`. -/
theorem realize_qf_distLang_congr_of_edist_eq {α : Type*} {n : ℕ} {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (ψ : distLang.BoundedFormula α n) (hψ : ψ.IsQF)
    {v : α → V} {xs : Fin n → V} {v' : α → W} {xs' : Fin n → W}
    (hed : ∀ x y : α ⊕ Fin n,
      G.edist (Sum.elim v xs x) (Sum.elim v xs y) =
        H.edist (Sum.elim v' xs' x) (Sum.elim v' xs' y)) :
    @BoundedFormula.Realize distLang V (distStructure G) α n ψ v xs ↔
      @BoundedFormula.Realize distLang W (distStructure H) α n ψ v' xs' :=
  realize_qf_distLang_congr_of_edist_le G H ψ hψ fun x y k _ ↦ by rw [hed x y]

/-! ## Completeness of $\mathcal{T}_\infty$, $\mathcal{T}_r^{\mathrm{inf}}$, and $\mathcal{T}_r$ -/

private def evalQFEmptyZero : distLang.BoundedFormula Empty 0 → Prop
  | .falsum => False
  | .equal _ _ => False
  | .rel _ _ => False
  | .imp f₁ f₂ => evalQFEmptyZero f₁ → evalQFEmptyZero f₂
  | .all _ => False

private lemma sentence_realize_iff_empty_elim {L : Language} {M : Type*} [L.Structure M]
    (σ : L.Sentence) :
    M ⊨ σ ↔ @BoundedFormula.Realize L M inferInstance Empty 0 σ Empty.elim Fin.elim0 := by
  change @BoundedFormula.Realize L M inferInstance Empty 0 σ default default ↔
    @BoundedFormula.Realize L M inferInstance Empty 0 σ Empty.elim Fin.elim0
  rw [Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0]

private lemma realize_qf_empty_zero_iff {M : Type*} [distLang.Structure M]
    (ψ : distLang.BoundedFormula Empty 0) (hψ : ψ.IsQF) :
    ψ.Realize (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M) ↔ evalQFEmptyZero ψ := by
  induction hψ with
  | falsum => simp only [evalQFEmptyZero, BoundedFormula.Realize]
  | of_isAtomic hAt =>
    cases hAt with
    | equal t₁ _ =>
      exact False.elim (Sum.elim Empty.elim Fin.elim0 (distTermVar t₁))
    | rel R ts =>
      cases R with
      | dist _ =>
        exact False.elim (Sum.elim Empty.elim Fin.elim0 (distTermVar (ts 0)))
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_imp, evalQFEmptyZero]
    exact imp_congr ih₁ ih₂

/-- Every quantifier-free `distLang`-sentence is either valid in all `distLang`-structures or
false in all `distLang`-structures. -/
theorem distLang_isQF_empty_zero_const (ψ : distLang.Sentence) (hψ : ψ.IsQF) :
    (∀ (M : Type*) [distLang.Structure M], M ⊨ ψ) ∨
      (∀ (M : Type*) [distLang.Structure M], ¬ M ⊨ ψ) := by
  by_cases h : evalQFEmptyZero ψ
  · exact Or.inl fun M _ ↦ (sentence_realize_iff_empty_elim ψ).mpr
      ((realize_qf_empty_zero_iff ψ hψ).mpr h)
  · exact Or.inr fun M _ hM ↦ h ((realize_qf_empty_zero_iff ψ hψ).mp
      ((sentence_realize_iff_empty_elim ψ).mp hM))

private lemma isComplete_distLang_of_qe {T : distLang.Theory}
    (hSat : T.IsSatisfiable) (hQE : T.HasQuantifierElimination) :
    T.IsComplete := by
  refine ⟨hSat, fun φ ↦ ?_⟩
  obtain ⟨ψ, hψ, hiff⟩ := hQE.exists_isQF φ
  rcases distLang_isQF_empty_zero_const ψ hψ with hT | hF
  · refine Or.inl (Theory.models_sentence_iff.mpr fun M ↦ ?_)
    have hM := BoundedFormula.realize_iff.mp
      (Theory.ModelsBoundedFormula.realize_boundedFormula hiff M
        (v := Empty.elim) (xs := Fin.elim0))
    exact (sentence_realize_iff_empty_elim φ).mpr
      (hM.mpr ((sentence_realize_iff_empty_elim ψ).mp (hT (M : Type))))
  · refine Or.inr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
    rw [Sentence.realize_not]
    have hM := BoundedFormula.realize_iff.mp
      (Theory.ModelsBoundedFormula.realize_boundedFormula hiff M
        (v := Empty.elim) (xs := Fin.elim0))
    intro hφ
    exact hF (M : Type) ((sentence_realize_iff_empty_elim ψ).mpr
      (hM.mp ((sentence_realize_iff_empty_elim φ).mp hφ)))

/-- **Corollary 3.4 in $\mathcal{L}'$ for $\mathcal{T}_\infty$**:
`T_infty_dist` is a complete theory. -/
theorem isComplete_T_infty_dist : T_infty_dist.IsComplete := by
  refine isComplete_distLang_of_qe ⟨@Theory.ModelType.mk distLang T_infty_dist (List ℕ)
    (distStructure GammaInftyGraph)
    ((distStructure_models_T_infty_dist_iff GammaInftyGraph).mpr gammaInftyGraph_models_T_infty)
    ⟨[]⟩⟩ qe_T_infty_dist

/-- **Corollary 3.4 in $\mathcal{L}'$ for
$\mathcal{T}_r^{\mathrm{inf}}$**: for every `r : ℕ`, `T_reg_inf_dist r` is a complete theory. -/
theorem isComplete_T_reg_inf_dist (r : ℕ) : (T_reg_inf_dist r).IsComplete :=
  isComplete_distLang_of_qe ⟨@Theory.ModelType.mk distLang (T_reg_inf_dist r) (GammaRegCarrier r)
    (distStructure (GammaRegGraph r))
    ((distStructure_models_T_reg_inf_dist_iff (GammaRegGraph r) r).mpr
      (gammaRegGraph_models_T_reg_inf r))
    (instNonemptyGammaRegCarrier r)⟩ (qe_T_reg_inf_dist r)

/-- **Corollary 3.4 in $\mathcal{L}'$ for
$\mathcal{T}_r$ ($r \ge 2$)**: `T_reg_dist r` is a complete theory whenever `2 ≤ r`. -/
theorem isComplete_T_reg_dist {r : ℕ} (hr : 2 ≤ r) : (T_reg_dist r).IsComplete :=
  isComplete_distLang_of_qe ⟨@Theory.ModelType.mk distLang (T_reg_dist r) (GammaRegCarrier r)
    (distStructure (GammaRegGraph r))
    ((distStructure_models_T_reg_dist_iff (GammaRegGraph r) r).mpr
      (gammaRegGraph_models_T_reg r))
    (instNonemptyGammaRegCarrier r)⟩ (qe_T_reg_dist hr)

private lemma graph_models_of_dist_models_onSentence {T : Language.graph.Theory}
    {Td : distLang.Theory} (hTd : Td.IsComplete) (hSat : T.IsSatisfiable)
    (hTransfer : ∀ (M : Type) (S : Language.graph.Structure M) [Nonempty M],
      @Theory.Model Language.graph M S T →
        ∃ G : SimpleGraph M, G.structure = S ∧
          @Theory.Model distLang M (distStructure G) Td) :
    T.IsComplete := by
  refine ⟨hSat, fun φ ↦ ?_⟩
  rcases hTd.2 (graphToDistLHom.onFormula φ) with hTrue | hFalse
  · refine Or.inl (Theory.models_sentence_iff.mpr fun M ↦ ?_)
    obtain ⟨G, hGs, hMd⟩ := hTransfer (M : Type) M.struc M.is_model
    have hsat := (Theory.models_sentence_iff.mp hTrue)
      (@Theory.ModelType.mk distLang Td (M : Type) (distStructure G) hMd M.nonempty')
    have hreal : @Formula.Realize distLang (M : Type) (distStructure G) Empty
        (graphToDistLHom.onFormula φ) Empty.elim := by
      have hsub : (default : Empty → (M : Type)) = Empty.elim := Subsingleton.elim _ _
      change @Formula.Realize distLang (M : Type) (distStructure G) Empty
        (graphToDistLHom.onFormula φ) default at hsat
      rwa [hsub] at hsat
    rw [realize_onFormula_graphToDistLHom G φ Empty.elim, hGs] at hreal
    change @Formula.Realize Language.graph (M : Type) M.struc Empty φ default
    rwa [Subsingleton.elim (default : Empty → (M : Type)) Empty.elim]
  · refine Or.inr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
    rw [Sentence.realize_not]
    obtain ⟨G, hGs, hMd⟩ := hTransfer (M : Type) M.struc M.is_model
    have hsat := (Theory.models_sentence_iff.mp hFalse)
      (@Theory.ModelType.mk distLang Td (M : Type) (distStructure G) hMd M.nonempty')
    rw [Sentence.realize_not] at hsat
    have hnot : ¬ @Formula.Realize distLang (M : Type) (distStructure G) Empty
        (graphToDistLHom.onFormula φ) Empty.elim := by
      have hsub : (default : Empty → (M : Type)) = Empty.elim := Subsingleton.elim _ _
      change ¬ @Formula.Realize distLang (M : Type) (distStructure G) Empty
        (graphToDistLHom.onFormula φ) default at hsat
      rwa [hsub] at hsat
    rw [realize_onFormula_graphToDistLHom G φ Empty.elim, hGs] at hnot
    change ¬ @Formula.Realize Language.graph (M : Type) M.struc Empty φ default
    rwa [Subsingleton.elim (default : Empty → (M : Type)) Empty.elim]

/-- **Corollary 3.4 for $\mathcal{T}_\infty$**: `T_infty` is a
complete theory in `Language.graph`. -/
theorem isComplete_T_infty : T_infty.IsComplete := by
  refine graph_models_of_dist_models_onSentence isComplete_T_infty_dist
    ⟨@Theory.ModelType.mk Language.graph T_infty (List ℕ) GammaInftyGraph.structure
      gammaInftyGraph_models_T_infty ⟨[]⟩⟩ ?_
  intro M S _ hM
  let _ : Language.graph.Structure M := S
  have hsg : M ⊨ Theory.simpleGraph :=
    hM.mono (by rw [T_infty_def]; exact Set.subset_union_left.trans Set.subset_union_left)
  obtain ⟨G, hGs⟩ := structure_eq_fromRel_of_model_simpleGraph hsg
  refine ⟨G, hGs, (distStructure_models_T_infty_dist_iff G).mpr ?_⟩
  rw [hGs]
  exact hM

/-- **Corollary 3.4 for $\mathcal{T}_r^{\mathrm{inf}}$**: for
every `r : ℕ`, `T_reg_inf r` is a complete theory in `Language.graph`. -/
theorem isComplete_T_reg_inf (r : ℕ) : (T_reg_inf r).IsComplete := by
  refine graph_models_of_dist_models_onSentence (isComplete_T_reg_inf_dist r)
    ⟨@Theory.ModelType.mk Language.graph (T_reg_inf r) (GammaRegCarrier r)
      (GammaRegGraph r).structure (gammaRegGraph_models_T_reg_inf r)
      (instNonemptyGammaRegCarrier r)⟩ ?_
  intro M S _ hM
  let _ : Language.graph.Structure M := S
  have hreg : M ⊨ T_reg r := hM.mono (by rw [T_reg_inf_def]; exact Set.subset_union_left)
  have hsg : M ⊨ Theory.simpleGraph :=
    hreg.mono (by rw [T_reg_def]; exact Set.subset_union_left.trans Set.subset_union_left)
  obtain ⟨G, hGs⟩ := structure_eq_fromRel_of_model_simpleGraph hsg
  refine ⟨G, hGs, (distStructure_models_T_reg_inf_dist_iff G r).mpr ?_⟩
  rw [hGs]
  exact hM

/-- **Corollary 3.4 for $\mathcal{T}_r$ ($r \ge 2$)**: `T_reg r`
is a complete theory in `Language.graph` whenever `2 ≤ r`. -/
theorem isComplete_T_reg {r : ℕ} (hr : 2 ≤ r) : (T_reg r).IsComplete := by
  refine graph_models_of_dist_models_onSentence (isComplete_T_reg_dist hr)
    ⟨@Theory.ModelType.mk Language.graph (T_reg r) (GammaRegCarrier r)
      (GammaRegGraph r).structure (gammaRegGraph_models_T_reg r)
      (instNonemptyGammaRegCarrier r)⟩ ?_
  intro M S _ hM
  let _ : Language.graph.Structure M := S
  have hsg : M ⊨ Theory.simpleGraph :=
    hM.mono (by rw [T_reg_def]; exact Set.subset_union_left.trans Set.subset_union_left)
  obtain ⟨G, hGs⟩ := structure_eq_fromRel_of_model_simpleGraph hsg
  refine ⟨G, hGs, (distStructure_models_T_reg_dist_iff G r).mpr ?_⟩
  rw [hGs]
  exact hM

/-! ## Prime Models of $\mathcal{T}_\infty$, $\mathcal{T}_r^{\mathrm{inf}}$, and $\mathcal{T}_r$ -/

private noncomputable def tupleBoundIsoDist {V : Type*} (G : SimpleGraph V) (K : ℕ) {n : ℕ}
    (a : Fin n → V) : distLang.BoundedFormula Empty n :=
  BoundedFormula.iInf fun p : Fin n × Fin n ↦
    if G.edist (a p.1) (a p.2) ≤ K then
      distAtomBoundedFormula (G.dist (a p.1) (a p.2))
        (.var (.inr p.1)) (.var (.inr p.2))
    else
      BoundedFormula.iInf fun d : Fin (K + 1) ↦
        ∼(distAtomBoundedFormula d.1 (.var (.inr p.1)) (.var (.inr p.2)))

private lemma realize_tupleBoundIsoDist_self {V : Type*} (G : SimpleGraph V) (K : ℕ) {n : ℕ}
    (a : Fin n → V) :
    @BoundedFormula.Realize distLang V (distStructure G) Empty n
      (tupleBoundIsoDist G K a) Empty.elim a := by
  let _ : distLang.Structure V := distStructure G
  simp only [tupleBoundIsoDist, BoundedFormula.realize_iInf]
  rintro ⟨i, j⟩
  split_ifs with hle
  · rw [realize_distAtomBoundedFormula_eq_relMap, relMap_distStructure]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var, Sum.elim_inr]
    obtain ⟨w, _⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top K) hle)
    exact w.reachable.coe_dist_eq_edist.symm
  · simp only [BoundedFormula.realize_iInf, BoundedFormula.realize_not,
      realize_distAtomBoundedFormula_eq_relMap, relMap_distStructure, Matrix.cons_val_zero,
      Matrix.cons_val_one, Term.realize_var, Sum.elim_inr]
    intro d hd
    exact hle (hd ▸ Nat.cast_le.mpr (Nat.lt_succ_iff.mp d.2))

private lemma edist_agree_of_realize_tupleBoundIsoDist {V : Type*} (G : SimpleGraph V) (K : ℕ)
    {n : ℕ} {a b : Fin n → V}
    (hb : @BoundedFormula.Realize distLang V (distStructure G) Empty n
      (tupleBoundIsoDist G K a) Empty.elim b) :
    ∀ i j : Fin n, ∀ k ≤ K, G.edist (a i) (a j) = k ↔ G.edist (b i) (b j) = k := by
  let _ : distLang.Structure V := distStructure G
  simp only [tupleBoundIsoDist, BoundedFormula.realize_iInf] at hb
  intro i j k hk
  have hbij := hb (i, j)
  dsimp only at hbij
  split_ifs at hbij with hle
  · rw [realize_distAtomBoundedFormula_eq_relMap, relMap_distStructure] at hbij
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var, Sum.elim_inr] at hbij
    obtain ⟨w, _⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top K) hle)
    have hed : G.edist (a i) (a j) = G.dist (a i) (a j) := w.reachable.coe_dist_eq_edist.symm
    rw [hed, hbij]
  · simp only [BoundedFormula.realize_iInf, BoundedFormula.realize_not,
      realize_distAtomBoundedFormula_eq_relMap, relMap_distStructure, Matrix.cons_val_zero,
      Matrix.cons_val_one, Term.realize_var, Sum.elim_inr] at hbij
    exact iff_of_false
      (fun heq ↦ hle (heq ▸ Nat.cast_le.mpr hk))
      (hbij ⟨k, Nat.lt_succ_of_le hk⟩)

private lemma isAtomicStructure_graph_of_edist_uniform_bound {V : Type} [Nonempty V]
    (G : SimpleGraph V) {Td : distLang.Theory} (hQE : Td.HasQuantifierElimination)
    (hMd : @Theory.Model distLang V (distStructure G) Td)
    (K₀ : ℕ) (hK₀ : ∀ x y : V, G.edist x y < ⊤ → G.edist x y ≤ K₀) :
    @PaperLib.FirstOrder.Language.IsAtomicStructure Language.graph V G.structure := by
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom_isExpansionOn G
  rw [@PaperLib.FirstOrder.Language.isAtomicStructure_iff Language.graph V G.structure]
  intro n a
  let φ₀ := tupleBoundIsoDist G K₀ a
  refine ⟨distToGraphBoundedFormula φ₀,
    (realize_distToGraphBoundedFormula G φ₀ Empty.elim a).mpr
      (realize_tupleBoundIsoDist_self G K₀ a),
    fun ψ hψ ↦ ?_⟩
  obtain ⟨θ, hθ_qf, hθ_iff⟩ := hQE.exists_isQF (graphToDistLHom.onBoundedFormula ψ)
  have hMV : ∀ b : Fin n → V,
      @BoundedFormula.Realize distLang V (distStructure G) Empty n
        (graphToDistLHom.onBoundedFormula ψ) Empty.elim b ↔
      @BoundedFormula.Realize distLang V (distStructure G) Empty n θ Empty.elim b := fun b ↦
    BoundedFormula.realize_iff.mp
      (Theory.ModelsBoundedFormula.realize_boundedFormula hθ_iff
        (@Theory.ModelType.mk distLang Td V (distStructure G) hMd inferInstance)
        (v := Empty.elim) (xs := b))
  have hθ_a : @BoundedFormula.Realize distLang V (distStructure G) Empty n θ Empty.elim a :=
    (hMV a).mp ((graphToDistLHom.realize_onBoundedFormula ψ).mpr hψ)
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  intro b
  have hsub : (default : Empty → V) = Empty.elim := Subsingleton.elim _ _
  rw [hsub, BoundedFormula.realize_imp, realize_distToGraphBoundedFormula]
  intro hb
  have hagree := edist_agree_of_realize_tupleBoundIsoDist G K₀ hb
  have hed : ∀ x y : Empty ⊕ Fin n, ∀ k ≤ distFormulaMaxK θ,
      G.edist (Sum.elim Empty.elim a x) (Sum.elim Empty.elim a y) = k ↔
        G.edist (Sum.elim Empty.elim b x) (Sum.elim Empty.elim b y) = k := by
    rintro (e | i) (e' | j) k _
    · exact Empty.elim e
    · exact Empty.elim e
    · exact Empty.elim e'
    · by_cases hk₀ : k ≤ K₀
      · exact hagree i j k hk₀
      · have hne_a : G.edist (a i) (a j) ≠ k := fun heq ↦
          hk₀ (Nat.cast_le.mp (heq ▸ hK₀ (a i) (a j) (heq ▸ ENat.natCast_lt_top k)))
        have hne_b : G.edist (b i) (b j) ≠ k := fun heq ↦
          hk₀ (Nat.cast_le.mp (heq ▸ hK₀ (b i) (b j) (heq ▸ ENat.natCast_lt_top k)))
        exact iff_of_false hne_a hne_b
  have hθ_b := (realize_qf_distLang_congr_of_edist_le G G θ hθ_qf hed).mp hθ_a
  exact (graphToDistLHom.realize_onBoundedFormula ψ).mp ((hMV b).mpr hθ_b)

private lemma isAtomicStructure_graph_of_connected {V : Type} [Nonempty V] (G : SimpleGraph V)
    {Td : distLang.Theory} (hQE : Td.HasQuantifierElimination)
    (hMd : @Theory.Model distLang V (distStructure G) Td)
    (hconn : G.Connected) :
    @PaperLib.FirstOrder.Language.IsAtomicStructure Language.graph V G.structure := by
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom_isExpansionOn G
  rw [@PaperLib.FirstOrder.Language.isAtomicStructure_iff Language.graph V G.structure]
  intro n a
  let K₀ : ℕ := Finset.univ.sup fun p : Fin n × Fin n ↦ G.dist (a p.1) (a p.2)
  let φ₀ := tupleBoundIsoDist G K₀ a
  refine ⟨distToGraphBoundedFormula φ₀,
    (realize_distToGraphBoundedFormula G φ₀ Empty.elim a).mpr
      (realize_tupleBoundIsoDist_self G K₀ a),
    fun ψ hψ ↦ ?_⟩
  obtain ⟨θ, hθ_qf, hθ_iff⟩ := hQE.exists_isQF (graphToDistLHom.onBoundedFormula ψ)
  have hMV : ∀ b : Fin n → V,
      @BoundedFormula.Realize distLang V (distStructure G) Empty n
        (graphToDistLHom.onBoundedFormula ψ) Empty.elim b ↔
      @BoundedFormula.Realize distLang V (distStructure G) Empty n θ Empty.elim b := fun b ↦
    BoundedFormula.realize_iff.mp
      (Theory.ModelsBoundedFormula.realize_boundedFormula hθ_iff
        (@Theory.ModelType.mk distLang Td V (distStructure G) hMd inferInstance)
        (v := Empty.elim) (xs := b))
  have hθ_a : @BoundedFormula.Realize distLang V (distStructure G) Empty n θ Empty.elim a :=
    (hMV a).mp ((graphToDistLHom.realize_onBoundedFormula ψ).mpr hψ)
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  intro b
  have hsub : (default : Empty → V) = Empty.elim := Subsingleton.elim _ _
  rw [hsub, BoundedFormula.realize_imp, realize_distToGraphBoundedFormula]
  intro hb
  have hagree := edist_agree_of_realize_tupleBoundIsoDist G K₀ hb
  have hed : ∀ x y : Empty ⊕ Fin n,
      G.edist (Sum.elim Empty.elim a x) (Sum.elim Empty.elim a y) =
        G.edist (Sum.elim Empty.elim b x) (Sum.elim Empty.elim b y) := by
    rintro (e | i) (e' | j)
    · exact Empty.elim e
    · exact Empty.elim e
    · exact Empty.elim e'
    · have hle : G.dist (a i) (a j) ≤ K₀ :=
        Finset.le_sup (f := fun p : Fin n × Fin n ↦ G.dist (a p.1) (a p.2))
          (Finset.mem_univ (i, j))
      have ha_eq : G.edist (a i) (a j) = G.dist (a i) (a j) :=
        (hconn (a i) (a j)).coe_dist_eq_edist.symm
      exact ha_eq.trans ((hagree i j (G.dist (a i) (a j)) hle).mp ha_eq).symm
  have hθ_b := (realize_qf_distLang_congr_of_edist_eq G G θ hθ_qf hed).mp hθ_a
  exact (graphToDistLHom.realize_onBoundedFormula ψ).mp ((hMV b).mpr hθ_b)

private lemma isAtomicStructure_distLang_of_isAtomicStructure_graph {V : Type}
    (G : SimpleGraph V)
    (hAt : @PaperLib.FirstOrder.Language.IsAtomicStructure Language.graph V G.structure) :
    @PaperLib.FirstOrder.Language.IsAtomicStructure distLang V (distStructure G) := by
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom_isExpansionOn G
  rw [@PaperLib.FirstOrder.Language.isAtomicStructure_iff Language.graph V G.structure] at hAt
  rw [@PaperLib.FirstOrder.Language.isAtomicStructure_iff distLang V (distStructure G)]
  intro n a
  obtain ⟨φ, hφ_a, hφ_imp⟩ := hAt n a
  refine ⟨graphToDistLHom.onBoundedFormula φ,
    (graphToDistLHom.realize_onBoundedFormula φ).mpr hφ_a,
    fun ψ hψ ↦ ?_⟩
  have hψ_g : @BoundedFormula.Realize Language.graph V G.structure Empty n
      (distToGraphBoundedFormula ψ) Empty.elim a :=
    (realize_distToGraphBoundedFormula G ψ Empty.elim a).mpr hψ
  have himp_g := hφ_imp (distToGraphBoundedFormula ψ) hψ_g
  rw [Sentence.Realize, BoundedFormula.realize_alls] at himp_g ⊢
  intro b
  have hsub : (default : Empty → V) = Empty.elim := Subsingleton.elim _ _
  have himp_b := himp_g b
  rw [hsub, BoundedFormula.realize_imp] at himp_b ⊢
  intro hφb
  exact (realize_distToGraphBoundedFormula G ψ Empty.elim b).mp
    (himp_b ((graphToDistLHom.realize_onBoundedFormula φ).mp hφb))

private lemma countable_gammaRegCarrier (r : ℕ) : Countable (GammaRegCarrier r) := by
  rcases r with _ | _ | r'
  · exact inferInstanceAs (Countable ℕ)
  · exact inferInstanceAs (Countable (ℕ × Bool))
  · exact inferInstanceAs (Countable {l : List (Fin (r' + 2)) // List.IsChain (· ≠ ·) l})

private lemma gammaRegGraph_zero_edist_le_one (x y : GammaRegCarrier 0)
    (hlt : (GammaRegGraph 0).edist x y < ⊤) : (GammaRegGraph 0).edist x y ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exfalso
    obtain ⟨w⟩ := SimpleGraph.edist_ne_top_iff_reachable.mp hlt.ne
    cases w with
    | nil => exact hxy rfl
    | @cons _ z _ hadj _ =>
      rw [gammaRegGraph_zero] at hadj
      exact hadj

private lemma gammaRegGraph_one_edist_le_one (x y : GammaRegCarrier 1)
    (hlt : (GammaRegGraph 1).edist x y < ⊤) : (GammaRegGraph 1).edist x y ≤ 1 := by
  obtain ⟨w⟩ := SimpleGraph.edist_ne_top_iff_reachable.mp hlt.ne
  have hfst : ∀ {u v : GammaRegCarrier 1}, (GammaRegGraph 1).Walk u v → u.1 = v.1 := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons u' z _ hadj _ ih =>
      have h' : u'.1 = z.1 ∧ u'.2 ≠ z.2 := (gammaRegGraph_one_adj u' z).mp hadj
      exact h'.1.trans ih
  have h1 := hfst w
  by_cases h2 : x.2 = y.2
  · have hxy : x = y := Prod.ext h1 h2
    subst hxy; simp
  · have hadj : (GammaRegGraph 1).Adj x y := (gammaRegGraph_one_adj x y).mpr ⟨h1, h2⟩
    exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le

/-- `GammaInftyGraph` on `List ℕ` is a prime model of `T_infty` in `Language.graph`. -/
theorem isPrimeModel_gammaInftyGraph :
    @PaperLib.FirstOrder.Language.Theory.IsPrimeModel Language.graph T_infty (List ℕ)
      GammaInftyGraph.structure := by
  let _ := GammaInftyGraph.structure
  have _ : (List ℕ) ⊨ T_infty := gammaInftyGraph_models_T_infty
  have _ : Nonempty (List ℕ) := ⟨[]⟩
  have hAt : @PaperLib.FirstOrder.Language.IsAtomicStructure Language.graph (List ℕ)
      GammaInftyGraph.structure :=
    isAtomicStructure_graph_of_connected GammaInftyGraph qe_T_infty_dist
      ((distStructure_models_T_infty_dist_iff GammaInftyGraph).mpr gammaInftyGraph_models_T_infty)
      gammaInftyGraph_connected
  exact PaperLib.FirstOrder.Language.Theory.IsComplete.isPrimeModel_of_isAtomicStructure
    isComplete_T_infty hAt

/-- `distStructure GammaInftyGraph` on `List ℕ` is a prime model of `T_infty_dist`. -/
theorem isPrimeModel_gammaInftyGraph_dist :
    @PaperLib.FirstOrder.Language.Theory.IsPrimeModel distLang T_infty_dist (List ℕ)
      (distStructure GammaInftyGraph) := by
  let _ := distStructure GammaInftyGraph
  have _ : (List ℕ) ⊨ T_infty_dist :=
    (distStructure_models_T_infty_dist_iff GammaInftyGraph).mpr gammaInftyGraph_models_T_infty
  have _ : Nonempty (List ℕ) := ⟨[]⟩
  have hAtG : @PaperLib.FirstOrder.Language.IsAtomicStructure Language.graph (List ℕ)
      GammaInftyGraph.structure :=
    isAtomicStructure_graph_of_connected GammaInftyGraph qe_T_infty_dist
      ((distStructure_models_T_infty_dist_iff GammaInftyGraph).mpr gammaInftyGraph_models_T_infty)
      gammaInftyGraph_connected
  exact PaperLib.FirstOrder.Language.Theory.IsComplete.isPrimeModel_of_isAtomicStructure
    isComplete_T_infty_dist
    (isAtomicStructure_distLang_of_isAtomicStructure_graph GammaInftyGraph hAtG)

/-- For `2 ≤ r`, `GammaRegGraph r` is a prime model of `T_reg r` in `Language.graph`. -/
theorem isPrimeModel_gammaRegGraph {r : ℕ} (hr : 2 ≤ r) :
    @PaperLib.FirstOrder.Language.Theory.IsPrimeModel Language.graph (T_reg r) (GammaRegCarrier r)
      (GammaRegGraph r).structure := by
  let _ := (GammaRegGraph r).structure
  have _ : Countable (GammaRegCarrier r) := countable_gammaRegCarrier r
  have _ : Nonempty (GammaRegCarrier r) := instNonemptyGammaRegCarrier r
  have _ : (GammaRegCarrier r) ⊨ T_reg r := gammaRegGraph_models_T_reg r
  have hAt : @PaperLib.FirstOrder.Language.IsAtomicStructure Language.graph (GammaRegCarrier r)
      (GammaRegGraph r).structure :=
    isAtomicStructure_graph_of_connected (GammaRegGraph r) (qe_T_reg_dist hr)
      ((distStructure_models_T_reg_dist_iff (GammaRegGraph r) r).mpr
        (gammaRegGraph_models_T_reg r))
      (gammaRegGraph_connected hr)
  exact PaperLib.FirstOrder.Language.Theory.IsComplete.isPrimeModel_of_isAtomicStructure
    (isComplete_T_reg hr) hAt

/-- For `2 ≤ r`, `distStructure (GammaRegGraph r)` is a prime model of `T_reg_dist r`. -/
theorem isPrimeModel_gammaRegGraph_dist {r : ℕ} (hr : 2 ≤ r) :
    @PaperLib.FirstOrder.Language.Theory.IsPrimeModel distLang (T_reg_dist r) (GammaRegCarrier r)
      (distStructure (GammaRegGraph r)) := by
  let _ := distStructure (GammaRegGraph r)
  have _ : Countable (GammaRegCarrier r) := countable_gammaRegCarrier r
  have _ : Nonempty (GammaRegCarrier r) := instNonemptyGammaRegCarrier r
  have _ : (GammaRegCarrier r) ⊨ T_reg_dist r :=
    (distStructure_models_T_reg_dist_iff (GammaRegGraph r) r).mpr (gammaRegGraph_models_T_reg r)
  have hAtG : @PaperLib.FirstOrder.Language.IsAtomicStructure Language.graph (GammaRegCarrier r)
      (GammaRegGraph r).structure :=
    isAtomicStructure_graph_of_connected (GammaRegGraph r) (qe_T_reg_dist hr)
      ((distStructure_models_T_reg_dist_iff (GammaRegGraph r) r).mpr
        (gammaRegGraph_models_T_reg r))
      (gammaRegGraph_connected hr)
  exact PaperLib.FirstOrder.Language.Theory.IsComplete.isPrimeModel_of_isAtomicStructure
    (isComplete_T_reg_dist hr)
    (isAtomicStructure_distLang_of_isAtomicStructure_graph (GammaRegGraph r) hAtG)

/-- For every `r : ℕ`, `GammaRegGraph r` is a prime model of `T_reg_inf r` in `Language.graph`. -/
theorem isPrimeModel_gammaRegGraph_inf (r : ℕ) :
    @PaperLib.FirstOrder.Language.Theory.IsPrimeModel Language.graph (T_reg_inf r)
      (GammaRegCarrier r) (GammaRegGraph r).structure := by
  let _ := (GammaRegGraph r).structure
  have _ : Countable (GammaRegCarrier r) := countable_gammaRegCarrier r
  have _ : Nonempty (GammaRegCarrier r) := instNonemptyGammaRegCarrier r
  have _ : (GammaRegCarrier r) ⊨ T_reg_inf r := gammaRegGraph_models_T_reg_inf r
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · have hbound : ∀ x y : GammaRegCarrier r,
        (GammaRegGraph r).edist x y < ⊤ → (GammaRegGraph r).edist x y ≤ 1 := by
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · exact gammaRegGraph_zero_edist_le_one
      · obtain rfl : r = 1 := by omega
        exact gammaRegGraph_one_edist_le_one
    have hAt : @PaperLib.FirstOrder.Language.IsAtomicStructure Language.graph (GammaRegCarrier r)
        (GammaRegGraph r).structure :=
      isAtomicStructure_graph_of_edist_uniform_bound (GammaRegGraph r) (qe_T_reg_inf_dist r)
        ((distStructure_models_T_reg_inf_dist_iff (GammaRegGraph r) r).mpr
          (gammaRegGraph_models_T_reg_inf r)) 1 hbound
    exact PaperLib.FirstOrder.Language.Theory.IsComplete.isPrimeModel_of_isAtomicStructure
      (isComplete_T_reg_inf r) hAt
  · have hAt : @PaperLib.FirstOrder.Language.IsAtomicStructure Language.graph (GammaRegCarrier r)
        (GammaRegGraph r).structure :=
      isAtomicStructure_graph_of_connected (GammaRegGraph r) (qe_T_reg_inf_dist r)
        ((distStructure_models_T_reg_inf_dist_iff (GammaRegGraph r) r).mpr
          (gammaRegGraph_models_T_reg_inf r))
        (gammaRegGraph_connected hr2)
    exact PaperLib.FirstOrder.Language.Theory.IsComplete.isPrimeModel_of_isAtomicStructure
      (isComplete_T_reg_inf r) hAt

/-- For every `r : ℕ`, `distStructure (GammaRegGraph r)` is a prime model of `T_reg_inf_dist r`. -/
theorem isPrimeModel_gammaRegGraph_inf_dist (r : ℕ) :
    @PaperLib.FirstOrder.Language.Theory.IsPrimeModel distLang (T_reg_inf_dist r)
      (GammaRegCarrier r) (distStructure (GammaRegGraph r)) := by
  let _ := distStructure (GammaRegGraph r)
  have _ : Countable (GammaRegCarrier r) := countable_gammaRegCarrier r
  have _ : Nonempty (GammaRegCarrier r) := instNonemptyGammaRegCarrier r
  have _ : (GammaRegCarrier r) ⊨ T_reg_inf_dist r :=
    (distStructure_models_T_reg_inf_dist_iff (GammaRegGraph r) r).mpr
      (gammaRegGraph_models_T_reg_inf r)
  have hAtG : @PaperLib.FirstOrder.Language.IsAtomicStructure Language.graph (GammaRegCarrier r)
      (GammaRegGraph r).structure := by
    rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have hbound : ∀ x y : GammaRegCarrier r,
          (GammaRegGraph r).edist x y < ⊤ → (GammaRegGraph r).edist x y ≤ 1 := by
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · exact gammaRegGraph_zero_edist_le_one
        · obtain rfl : r = 1 := by omega
          exact gammaRegGraph_one_edist_le_one
      exact isAtomicStructure_graph_of_edist_uniform_bound (GammaRegGraph r) (qe_T_reg_inf_dist r)
        ((distStructure_models_T_reg_inf_dist_iff (GammaRegGraph r) r).mpr
          (gammaRegGraph_models_T_reg_inf r)) 1 hbound
    · exact isAtomicStructure_graph_of_connected (GammaRegGraph r) (qe_T_reg_inf_dist r)
        ((distStructure_models_T_reg_inf_dist_iff (GammaRegGraph r) r).mpr
          (gammaRegGraph_models_T_reg_inf r))
        (gammaRegGraph_connected hr2)
  exact PaperLib.FirstOrder.Language.Theory.IsComplete.isPrimeModel_of_isAtomicStructure
    (isComplete_T_reg_inf_dist r)
    (isAtomicStructure_distLang_of_isAtomicStructure_graph (GammaRegGraph r) hAtG)

/-! ## Counterexamples for Literal `T_reg r` ($r \in \{0, 1\}$) -/

private lemma isAcyclic_bot {V : Type*} : (⊥ : SimpleGraph V).IsAcyclic := by
  intro u c hc
  have h3 := hc.three_le_length
  cases c with
  | nil => simp at h3
  | @cons _ v _ hadj _ => exact hadj

private lemma model_T_reg_zero_bot {V : Type*} :
    @Theory.Model Language.graph V (⊥ : SimpleGraph V).structure (T_reg 0) := by
  rw [model_T_reg_iff]
  refine ⟨isAcyclic_bot, fun x ↦ ?_⟩
  have hem : (⊥ : SimpleGraph V).neighborSet x = ∅ := by ext y; simp [SimpleGraph.neighborSet]
  rw [hem]
  exact ⟨Set.finite_empty, Set.ncard_empty V⟩

private lemma isAcyclic_top_bool : (⊤ : SimpleGraph Bool).IsAcyclic := by
  intro u c hc
  have h3 := hc.three_le_length
  have hnd := hc.support_nodup
  have hcard : c.support.tail.length ≤ Fintype.card Bool := hnd.length_le_card
  rw [List.length_tail, Walk.length_support, Fintype.card_bool] at hcard
  omega

private lemma model_T_reg_one_top_bool :
    @Theory.Model Language.graph Bool (⊤ : SimpleGraph Bool).structure (T_reg 1) := by
  rw [model_T_reg_iff]
  refine ⟨isAcyclic_top_bool, fun x ↦ ?_⟩
  have heq : (⊤ : SimpleGraph Bool).neighborSet x = {!x} := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.top_adj, Set.mem_singleton_iff]
    cases x <;> cases y <;> decide
  rw [heq]
  exact ⟨Set.finite_singleton (!x), Set.ncard_singleton (!x)⟩

private def twoEdgesGraph : SimpleGraph (Bool × Bool) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

private lemma isAcyclic_twoEdgesGraph : twoEdgesGraph.IsAcyclic := by
  intro u c hc
  have h3 := hc.three_le_length
  have hnd := hc.support_nodup
  have hfst : ∀ {x y : Bool × Bool} (w : twoEdgesGraph.Walk x y) (z : Bool × Bool),
      z ∈ w.support → z.1 = x.1 := by
    intro x y w z hz
    induction w with
    | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; rw [hz]
    | @cons a b _ hadj q ih =>
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · rfl
      · exact (ih hz).trans hadj.1.symm
  let f : Bool → Bool × Bool := fun b ↦ (u.1, b)
  have hsub' : c.support.tail ⊆ (Finset.univ.image f : Finset (Bool × Bool)).toList := fun z hz ↦
    Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨z.2, Finset.mem_univ _,
      Prod.ext (hfst c z (List.mem_of_mem_tail hz)).symm rfl⟩)
  have hle : c.support.tail.length ≤ (Finset.univ.image f : Finset (Bool × Bool)).card := by
    simpa [Finset.length_toList] using hnd.length_le_of_subset hsub'
  have hcard : (Finset.univ.image f : Finset (Bool × Bool)).card ≤ 2 :=
    (Finset.card_image_le).trans (by simp)
  rw [List.length_tail, Walk.length_support] at hle
  omega

private lemma model_T_reg_one_twoEdgesGraph :
    @Theory.Model Language.graph (Bool × Bool) twoEdgesGraph.structure (T_reg 1) := by
  rw [model_T_reg_iff]
  refine ⟨isAcyclic_twoEdgesGraph, fun x ↦ ?_⟩
  have heq : twoEdgesGraph.neighborSet x = {(x.1, !x.2)} := by
    ext y
    rcases x with ⟨b₁, b₂⟩; rcases y with ⟨c₁, c₂⟩
    simp only [SimpleGraph.mem_neighborSet, twoEdgesGraph, Set.mem_singleton_iff, Prod.mk.injEq]
    cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> decide
  rw [heq]
  exact ⟨Set.finite_singleton _, Set.ncard_singleton _⟩

/-- **Counterexample ($r = 0$, completeness)**: literal `T_reg 0` and
`T_reg_dist 0` are not complete theories, separated by the 1-vertex and
2-vertex edgeless graphs. -/
theorem counterexample_T_reg_zero_not_complete :
    ¬ (T_reg 0).IsComplete ∧ ¬ (T_reg_dist 0).IsComplete := by
  let _ : Language.graph.Structure Unit := (⊥ : SimpleGraph Unit).structure
  let _ : Language.graph.Structure Bool := (⊥ : SimpleGraph Bool).structure
  let _ : distLang.Structure Unit := distStructure (⊥ : SimpleGraph Unit)
  let _ : distLang.Structure Bool := distStructure (⊥ : SimpleGraph Bool)
  have hU_g : Unit ⊨ T_reg 0 := model_T_reg_zero_bot
  have hB_g : Bool ⊨ T_reg 0 := model_T_reg_zero_bot
  have hU_d : Unit ⊨ T_reg_dist 0 := (distStructure_models_T_reg_dist_iff _ 0).mpr hU_g
  have hB_d : Bool ⊨ T_reg_dist 0 := (distStructure_models_T_reg_dist_iff _ 0).mpr hB_g
  have hU_not : ¬ Unit ⊨ cardAtLeastSentence Language.graph 2 := by
    rw [realize_cardAtLeastSentence]
    rintro ⟨f, hf⟩
    exact hf.ne (by decide : (0 : Fin 2) ≠ 1) (Subsingleton.elim _ _)
  have hB_yes : Bool ⊨ cardAtLeastSentence Language.graph 2 := by
    rw [realize_cardAtLeastSentence]
    refine ⟨![false, true], fun i j h ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  have hU_not_d : ¬ Unit ⊨ cardAtLeastSentence distLang 2 := by
    rw [realize_cardAtLeastSentence]
    rintro ⟨f, hf⟩
    exact hf.ne (by decide : (0 : Fin 2) ≠ 1) (Subsingleton.elim _ _)
  have hB_yes_d : Bool ⊨ cardAtLeastSentence distLang 2 := by
    rw [realize_cardAtLeastSentence]
    refine ⟨![false, true], fun i j h ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun ⟨_, hc⟩ ↦ ?_⟩
  · rcases hc (cardAtLeastSentence Language.graph 2) with hT | hF
    · exact hU_not ((Theory.models_sentence_iff.mp hT)
        (@Theory.ModelType.mk _ _ Unit _ hU_g inferInstance))
    · have hB := (Theory.models_sentence_iff.mp hF)
        (@Theory.ModelType.mk _ _ Bool _ hB_g inferInstance)
      rw [Sentence.realize_not] at hB
      exact hB hB_yes
  · rcases hc (cardAtLeastSentence distLang 2) with hT | hF
    · exact hU_not_d ((Theory.models_sentence_iff.mp hT)
        (@Theory.ModelType.mk _ _ Unit _ hU_d inferInstance))
    · have hB := (Theory.models_sentence_iff.mp hF)
        (@Theory.ModelType.mk _ _ Bool _ hB_d inferInstance)
      rw [Sentence.realize_not] at hB
      exact hB hB_yes_d

/-- **Counterexample ($r = 0$, quantifier elimination)**: literal `T_reg_dist 0`
does not admit quantifier elimination in `distLang`. -/
theorem counterexample_T_reg_zero_not_qe_dist :
    ¬ (T_reg_dist 0).HasQuantifierElimination := by
  intro hQE
  obtain ⟨ψ, hψ, hiff⟩ := hQE.exists_isQF (cardAtLeastSentence distLang 2)
  let _ : distLang.Structure Unit := distStructure (⊥ : SimpleGraph Unit)
  let _ : distLang.Structure Bool := distStructure (⊥ : SimpleGraph Bool)
  have hU_d : Unit ⊨ T_reg_dist 0 :=
    (distStructure_models_T_reg_dist_iff _ 0).mpr model_T_reg_zero_bot
  have hB_d : Bool ⊨ T_reg_dist 0 :=
    (distStructure_models_T_reg_dist_iff _ 0).mpr model_T_reg_zero_bot
  have hU_eq := BoundedFormula.realize_iff.mp
    (Theory.ModelsBoundedFormula.realize_boundedFormula hiff
      (@Theory.ModelType.mk _ _ Unit _ hU_d inferInstance) (v := Empty.elim) (xs := Fin.elim0))
  have hB_eq := BoundedFormula.realize_iff.mp
    (Theory.ModelsBoundedFormula.realize_boundedFormula hiff
      (@Theory.ModelType.mk _ _ Bool _ hB_d inferInstance) (v := Empty.elim) (xs := Fin.elim0))
  have hU_not : ¬ Unit ⊨ cardAtLeastSentence distLang 2 := by
    rw [realize_cardAtLeastSentence]
    rintro ⟨f, hf⟩
    exact hf.ne (by decide : (0 : Fin 2) ≠ 1) (Subsingleton.elim _ _)
  have hB_yes : Bool ⊨ cardAtLeastSentence distLang 2 := by
    rw [realize_cardAtLeastSentence]
    refine ⟨![false, true], fun i j h ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  rcases distLang_isQF_empty_zero_const ψ hψ with hT | hF
  · exact hU_not ((sentence_realize_iff_empty_elim _).mpr
      (hU_eq.mpr ((sentence_realize_iff_empty_elim ψ).mp (hT Unit))))
  · exact hF Bool ((sentence_realize_iff_empty_elim ψ).mpr
      (hB_eq.mp ((sentence_realize_iff_empty_elim _).mp hB_yes)))

/-- **Counterexample ($r = 0$, strong minimality)**: the finite 1-vertex edgeless
graph models `T_reg 0` and is not strongly minimal. -/
theorem counterexample_T_reg_zero_not_stronglyMinimal :
    @Theory.Model Language.graph Unit (⊥ : SimpleGraph Unit).structure (T_reg 0) ∧
      ¬ @Language.IsStronglyMinimal Language.graph Unit (⊥ : SimpleGraph Unit).structure := by
  refine ⟨model_T_reg_zero_bot, fun hsm ↦ ?_⟩
  let _ := (⊥ : SimpleGraph Unit).structure
  exact not_infinite_iff_finite.mpr inferInstance (Language.isStronglyMinimal_iff.mp hsm).1

/-- **Counterexample ($r = 1$, completeness)**: literal `T_reg 1` and
`T_reg_dist 1` are not complete theories, separated by $K_2$ and
$K_2 \sqcup K_2$. -/
theorem counterexample_T_reg_one_not_complete :
    ¬ (T_reg 1).IsComplete ∧ ¬ (T_reg_dist 1).IsComplete := by
  let _ : Language.graph.Structure Bool := (⊤ : SimpleGraph Bool).structure
  let _ : Language.graph.Structure (Bool × Bool) := twoEdgesGraph.structure
  let _ : distLang.Structure Bool := distStructure (⊤ : SimpleGraph Bool)
  let _ : distLang.Structure (Bool × Bool) := distStructure twoEdgesGraph
  have h2_g : Bool ⊨ T_reg 1 := model_T_reg_one_top_bool
  have h4_g : (Bool × Bool) ⊨ T_reg 1 := model_T_reg_one_twoEdgesGraph
  have h2_d : Bool ⊨ T_reg_dist 1 := (distStructure_models_T_reg_dist_iff _ 1).mpr h2_g
  have h4_d : (Bool × Bool) ⊨ T_reg_dist 1 := (distStructure_models_T_reg_dist_iff _ 1).mpr h4_g
  have h2_not : ¬ Bool ⊨ cardAtLeastSentence Language.graph 3 := by
    rw [realize_cardAtLeastSentence]
    rintro ⟨f, hf⟩
    have hcard := Fintype.card_le_of_injective f hf
    simp at hcard
  have h4_yes : (Bool × Bool) ⊨ cardAtLeastSentence Language.graph 3 := by
    rw [realize_cardAtLeastSentence]
    refine ⟨![(false, false), (false, true), (true, false)], fun i j h ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  have h2_not_d : ¬ Bool ⊨ cardAtLeastSentence distLang 3 := by
    rw [realize_cardAtLeastSentence]
    rintro ⟨f, hf⟩
    have hcard := Fintype.card_le_of_injective f hf
    simp at hcard
  have h4_yes_d : (Bool × Bool) ⊨ cardAtLeastSentence distLang 3 := by
    rw [realize_cardAtLeastSentence]
    refine ⟨![(false, false), (false, true), (true, false)], fun i j h ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun ⟨_, hc⟩ ↦ ?_⟩
  · rcases hc (cardAtLeastSentence Language.graph 3) with hT | hF
    · exact h2_not ((Theory.models_sentence_iff.mp hT)
        (@Theory.ModelType.mk _ _ Bool _ h2_g inferInstance))
    · have h4 := (Theory.models_sentence_iff.mp hF)
        (@Theory.ModelType.mk _ _ (Bool × Bool) _ h4_g inferInstance)
      rw [Sentence.realize_not] at h4
      exact h4 h4_yes
  · rcases hc (cardAtLeastSentence distLang 3) with hT | hF
    · exact h2_not_d ((Theory.models_sentence_iff.mp hT)
        (@Theory.ModelType.mk _ _ Bool _ h2_d inferInstance))
    · have h4 := (Theory.models_sentence_iff.mp hF)
        (@Theory.ModelType.mk _ _ (Bool × Bool) _ h4_d inferInstance)
      rw [Sentence.realize_not] at h4
      exact h4 h4_yes_d

/-- **Counterexample ($r = 1$, quantifier elimination)**: literal `T_reg_dist 1`
does not admit quantifier elimination in `distLang`. -/
theorem counterexample_T_reg_one_not_qe_dist :
    ¬ (T_reg_dist 1).HasQuantifierElimination := by
  intro hQE
  obtain ⟨ψ, hψ, hiff⟩ := hQE.exists_isQF (cardAtLeastSentence distLang 3)
  let _ : distLang.Structure Bool := distStructure (⊤ : SimpleGraph Bool)
  let _ : distLang.Structure (Bool × Bool) := distStructure twoEdgesGraph
  have h2_d : Bool ⊨ T_reg_dist 1 :=
    (distStructure_models_T_reg_dist_iff _ 1).mpr model_T_reg_one_top_bool
  have h4_d : (Bool × Bool) ⊨ T_reg_dist 1 :=
    (distStructure_models_T_reg_dist_iff _ 1).mpr model_T_reg_one_twoEdgesGraph
  have h2_eq := BoundedFormula.realize_iff.mp
    (Theory.ModelsBoundedFormula.realize_boundedFormula hiff
      (@Theory.ModelType.mk _ _ Bool _ h2_d inferInstance) (v := Empty.elim) (xs := Fin.elim0))
  have h4_eq := BoundedFormula.realize_iff.mp
    (Theory.ModelsBoundedFormula.realize_boundedFormula hiff
      (@Theory.ModelType.mk _ _ (Bool × Bool) _ h4_d inferInstance)
      (v := Empty.elim) (xs := Fin.elim0))
  have h2_not : ¬ Bool ⊨ cardAtLeastSentence distLang 3 := by
    rw [realize_cardAtLeastSentence]
    rintro ⟨f, hf⟩
    have hcard := Fintype.card_le_of_injective f hf
    simp at hcard
  have h4_yes : (Bool × Bool) ⊨ cardAtLeastSentence distLang 3 := by
    rw [realize_cardAtLeastSentence]
    refine ⟨![(false, false), (false, true), (true, false)], fun i j h ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  rcases distLang_isQF_empty_zero_const ψ hψ with hT | hF
  · exact h2_not ((sentence_realize_iff_empty_elim _).mpr
      (h2_eq.mpr ((sentence_realize_iff_empty_elim ψ).mp (hT Bool))))
  · exact hF (Bool × Bool) ((sentence_realize_iff_empty_elim ψ).mpr
      (h4_eq.mp ((sentence_realize_iff_empty_elim _).mp h4_yes)))

/-- **Counterexample ($r = 1$, strong minimality)**: the finite 2-vertex graph
$K_2$ models `T_reg 1` and is not strongly minimal. -/
theorem counterexample_T_reg_one_not_stronglyMinimal :
    @Theory.Model Language.graph Bool (⊤ : SimpleGraph Bool).structure (T_reg 1) ∧
      ¬ @Language.IsStronglyMinimal Language.graph Bool (⊤ : SimpleGraph Bool).structure := by
  refine ⟨model_T_reg_one_top_bool, fun hsm ↦ ?_⟩
  let _ := (⊤ : SimpleGraph Bool).structure
  exact not_infinite_iff_finite.mpr inferInstance (Language.isStronglyMinimal_iff.mp hsm).1

end Papers.arxiv_2309_00991
