module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bianca Truthe, "Merging two Hierarchies of
   Internal Contextual Grammars with Subregular Selection", arXiv:2309.08724,
   https://arxiv.org/abs/2309.08724, DOI: https://doi.org/10.4204/EPTCS.388.12. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08724.SubregularHierarchy
public import Papers.arxiv_2309_08724.PowerWitness
public import Papers.arxiv_2309_08724.RuleWitnesses
public import Papers.arxiv_2309_08724.VariableWitness
public import Papers.arxiv_2309_08724.StateWitnesses
public import Papers.arxiv_2309_08724.StructuralSeparations
public import Papers.arxiv_2309_08724.CircularPowerSeparations

/-!
# Merging the Structural and Resource-Restricted Hierarchies: Lemmas 3.7–3.14 & Theorem 3.15

This module formalizes Lemmas 3.7–3.14, Figure 2, Figure 3, and **Theorem 3.15** of
`arXiv:2309.08724`
(`ic-hier-comp-rev.tex`, lines 524–648 and 959–1202):

* **Lemma 3.7 (`ic_l_P1_FIN`)**: `cIC(RL_1^P) = cIC(FIN)`.
* **Lemma 3.8 (`ic_incomp_P2_mon_ps_circ`)**: for every `n ≥ 2`, `cIC(RL_n^P)` is incomparable to
  `cIC(MON)`, `cIC(NIL)`, `cIC(COMB)`, `cIC(DEF)`, `cIC(ORD)`, `cIC(NC)`, `cIC(PS)`, `cIC(SUF)`,
  `cIC(COMM)`, and `cIC(CIRC)`.
* **Lemma 3.9 (`ic_comp_mon_Z1`)**: `cIC(MON) = cIC(REG_1^Z)`.
* **Lemma 3.10 (`ic_comp_comb_Z2`)**: `cIC(COMB) ⊂ cIC(REG_2^Z)`.
* **Lemma 3.11 (`ic_incomp_Z2_fin_ps`)**: for every `n ≥ 2`, `cIC(REG_n^Z)` is incomparable to
  `cIC(FIN)`, `cIC(NIL)`, `cIC(DEF)`, `cIC(ORD)`, `cIC(NC)`, and `cIC(PS)`.
* **Lemma 3.12 (`ic_incomp_Z2_comm_circ`)**: for every `n ≥ 2`, `cIC(REG_n^Z)` is incomparable to
  `cIC(COMM)` and `cIC(CIRC)`.
* **Lemma 3.13 (`ic_comp_def_V1`)**: `cIC(DEF) ⊂ cIC(RL_1^V)`.
* **Lemma 3.14 (`ic_incomp_V1_ord_ps_comm_circ`)**: for every `n ≥ 1`, `cIC(RL_n^V)` is
  incomparable to `cIC(ORD)`, `cIC(NC)`, `cIC(PS)`, `cIC(COMM)`, and `cIC(CIRC)`.
* **Theorem 3.15 (`th_ec_comp`)**: all equalities (`cIC(REG) = cIC(UF)`, `cIC(MON) = cIC(REG_1^Z)`,
  `cIC(RL_1^P) = cIC(FIN)`), the dashed inclusion (`cIC(ORD) ⊆ cIC(NC)`), all solid proper
  inclusions `X ⊂ Y` depicted in Figure 3 (`Fig3SolidArrow`) and Figure 2, and all non-exception
  incomparability relations hold unconditionally under standard Lean axioms.
-/

public section

open scoped Computability
open PaperLib

namespace Papers.arxiv_2309_08724

/-! ## Lemmas 3.7 and 3.8 (`RL_n^P` relations) -/

/-- **Lemma 3.7 (`\label{ic-l-P1-FIN}`, `ic-hier-comp-rev.tex` lines 959–976)**:
`\mathcal{IC}(\mathit{RL}_1^P) = \mathcal{IC}(\mathit{FIN})`. -/
theorem ic_l_P1_FIN : cIC (.rlP 1) = cIC .fin := by
  apply LanguageFamily.Subset.antisymm
  · exact l_context_gramm_monoton fun _ _ _ h ↦ h.finite_of_le_one
  · refine cIC_subset_of_sum_decomp fun α _ L hfin ↦ ?_
    classical
    refine ⟨hfin.toFinset.toList.map fun w ↦ ({w} : Language α), ?_, ?_⟩
    · intro S hS
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hS
      exact Language.HasRightLinearRuleBound.of_singleton w
    · ext w
      have hmem_sum : ∀ (ws : List (List α)),
          w ∈ (ws.map fun u ↦ ({u} : Language α)).sum ↔ w ∈ ws := by
        intro ws; induction ws with
        | nil => simp [Language.notMem_zero]
        | cons u ws ih =>
          simp only [List.map_cons, List.sum_cons, Language.mem_add, List.mem_cons, ih]
          rfl
      rw [hmem_sum, Finset.mem_toList, hfin.mem_toFinset]
      rfl

/-- **Lemma 3.8 (`\label{ic-incomp-P2-mon-ps-circ}`, `ic-hier-comp-rev.tex` lines 978–985)**:
for every `n ≥ 2`, `\mathcal{IC}(\mathit{RL}_n^P)` is incomparable to `\mathcal{IC}(\mathit{MON})`,
`\mathcal{IC}(\mathit{NIL})`, `\mathcal{IC}(\mathit{COMB})`, `\mathcal{IC}(\mathit{DEF})`,
`\mathcal{IC}(\mathit{ORD})`, `\mathcal{IC}(\mathit{NC})`, `\mathcal{IC}(\mathit{PS})`,
`\mathcal{IC}(\mathit{SUF})`, `\mathcal{IC}(\mathit{COMM})`, and `\mathcal{IC}(\mathit{CIRC})`. -/
theorem ic_incomp_P2_mon_ps_circ {n : ℕ} (hn : 2 ≤ n) :
    LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .mon) ∧
    LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .nil) ∧
    LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .comb) ∧
    LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .def_) ∧
    LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .ord) ∧
    LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .nc) ∧
    LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .ps) ∧
    LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .suf) ∧
    LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .comm) ∧
    LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .circ) := by
  have hP2_sub : cIC (.rlP 2) ⊆ cIC (.rlP n) :=
    l_context_gramm_monoton fun _ _ _ h ↦ h.mono hn
  have hnot_ps : ¬ cIC (.rlP n) ⊆ cIC .ps := fun h ↦
    ic_comp_l1.2.2.2 ((LanguageFamily.Subset.trans hP2_sub h) AlphaL1 langL1 ic_comp_l1.2.1)
  have hnot_circ : ¬ cIC (.rlP n) ⊆ cIC .circ := fun h ↦
    ic_comp_l2.2.2.2.2.2.1
      ((LanguageFamily.Subset.trans hP2_sub h) AlphaL2 langL2 ic_comp_l2.2.2.2.1)
  have hnot_mon_P : ¬ cIC .mon ⊆ cIC (.rlP n) := fun h ↦
    (ic_comp_l3 (by omega : 1 ≤ n)).2.2 (h (AlphaL3 n) (langL3 n) (ic_comp_l3 (by omega)).1)
  have hps_of : ∀ F : SubregEntry, Relation.ReflTransGen Fig1Arrow F .ps →
      ¬ cIC (.rlP n) ⊆ cIC F.toFamily := fun F hp h ↦
    hnot_ps (LanguageFamily.Subset.trans h (l_context_gramm_monoton (subset_of_fig1Path hp)))
  have hmon_to : ∀ F : SubregEntry, Relation.ReflTransGen Fig1Arrow .mon F →
      ¬ cIC F.toFamily ⊆ cIC (.rlP n) := fun F hp h ↦
    hnot_mon_P (LanguageFamily.Subset.trans (l_context_gramm_monoton (subset_of_fig1Path hp)) h)
  refine ⟨⟨hps_of .mon ((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_suf |>.tail .suf_ps),
           hnot_mon_P⟩,
          ⟨hps_of .nil (((Relation.ReflTransGen.single .nil_def).tail .def_ord).tail .ord_nc
             |>.tail .nc_ps),
           hmon_to .nil ((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_nil)⟩,
          ⟨hps_of .comb (((Relation.ReflTransGen.single .comb_def).tail .def_ord).tail .ord_nc
             |>.tail .nc_ps),
           fun h ↦ hnot_mon_P (LanguageFamily.Subset.trans cIC_mon_subset_cIC_comb h)⟩,
          ⟨hps_of .def_ (((Relation.ReflTransGen.single .def_ord).tail .ord_nc).tail .nc_ps),
           hmon_to .def_ (((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_nil).tail
             .nil_def)⟩,
          ⟨hps_of .ord ((Relation.ReflTransGen.single .ord_nc).tail .nc_ps),
           hmon_to .ord ((((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_nil).tail
             .nil_def).tail .def_ord)⟩,
          ⟨hps_of .nc (.single .nc_ps),
           hmon_to .nc (((((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_nil).tail
             .nil_def).tail .def_ord).tail .ord_nc)⟩,
          ⟨hnot_ps,
           hmon_to .ps (((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_suf).tail
             .suf_ps)⟩,
          ⟨hps_of .suf (.single .suf_ps),
           hmon_to .suf ((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_suf)⟩,
          ⟨fun h ↦ hnot_circ
             (LanguageFamily.Subset.trans h (l_context_gramm_monoton Fig1Arrow.comm_circ.subset)),
           hmon_to .comm ((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_comm)⟩,
          ⟨hnot_circ,
           hmon_to .circ (((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_comm).tail
             .comm_circ)⟩⟩

/-! ## Lemmas 3.9, 3.10, 3.11, and 3.12 (`REG_n^Z` relations) -/

/-- **Lemma 3.9 (`\label{ic-comp-mon-Z1}`, `ic-hier-comp-rev.tex` lines 1016–1022)**:
`\mathcal{IC}(\mathit{MON}) = \mathcal{IC}(\mathit{REG}_1^Z)`. -/
theorem ic_comp_mon_Z1 : cIC .mon = cIC (.regZ 1) := by
  apply LanguageFamily.Subset.antisymm
  · exact l_context_gramm_monoton Fig1Arrow.mon_regZ1.subset
  · refine cIC_subset_of_nonempty_sel fun α _ L hZ1 hne ↦ ?_
    rcases hZ1.eq_zero_or_univ_of_le_one with rfl | rfl
    · exact absurd rfl hne
    · exact Language.isMonoidal_top

/-- **Lemma 3.10 (`\label{ic-comp-comb-Z2}`, `ic-hier-comp-rev.tex` lines 1024–1035)**:
`\mathcal{IC}(\mathit{COMB}) ⊂ \mathcal{IC}(\mathit{REG}_2^Z)`. -/
theorem ic_comp_comb_Z2 : cIC .comb ⊂ cIC (.regZ 2) := by
  refine ⟨l_context_gramm_monoton Fig1Arrow.comb_regZ2.subset, fun h ↦ ?_⟩
  have hcomb_ps : cIC .comb ⊆ cIC .ps :=
    l_context_gramm_monoton (subset_of_fig1Path
      ((((Relation.ReflTransGen.single Fig1Arrow.comb_def).tail .def_ord).tail .ord_nc).tail
        .nc_ps))
  exact ic_comp_l1.2.2.2 ((LanguageFamily.Subset.trans h hcomb_ps) AlphaL1 langL1 ic_comp_l1.2.2.1)

/-- **Lemma 3.11 (`\label{ic-incomp-Z2-fin-ps}`, `ic-hier-comp-rev.tex` lines 1037–1050)**:
for every `n ≥ 2`, `\mathcal{IC}(\mathit{REG}_n^Z)` is incomparable to `\mathcal{IC}(\mathit{FIN})`,
`\mathcal{IC}(\mathit{NIL})`, `\mathcal{IC}(\mathit{DEF})`, `\mathcal{IC}(\mathit{ORD})`,
`\mathcal{IC}(\mathit{NC})`, and `\mathcal{IC}(\mathit{PS})`. -/
theorem ic_incomp_Z2_fin_ps {n : ℕ} (hn : 2 ≤ n) :
    LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .fin) ∧
    LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .nil) ∧
    LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .def_) ∧
    LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .ord) ∧
    LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .nc) ∧
    LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .ps) := by
  have hZ2_sub : cIC (.regZ 2) ⊆ cIC (.regZ n) :=
    l_context_gramm_monoton fun _ _ _ h ↦ h.mono hn
  have hnot_ps : ¬ cIC (.regZ n) ⊆ cIC .ps := fun h ↦
    ic_comp_l1.2.2.2 ((LanguageFamily.Subset.trans hZ2_sub h) AlphaL1 langL1 ic_comp_l1.2.2.1)
  have hnot_fin_Z : ¬ cIC .fin ⊆ cIC (.regZ n) := fun h ↦
    (ic_comp_l6 hn).2 (h (Fin n) (langL6 n) (ic_comp_l6 hn).1)
  have hps_of : ∀ F : SubregEntry, Relation.ReflTransGen Fig1Arrow F .ps →
      ¬ cIC (.regZ n) ⊆ cIC F.toFamily := fun F hp h ↦
    hnot_ps (LanguageFamily.Subset.trans h (l_context_gramm_monoton (subset_of_fig1Path hp)))
  have hfin_to : ∀ F : SubregEntry, Relation.ReflTransGen Fig1Arrow .fin F →
      ¬ cIC F.toFamily ⊆ cIC (.regZ n) := fun F hp h ↦
    hnot_fin_Z (LanguageFamily.Subset.trans (l_context_gramm_monoton (subset_of_fig1Path hp)) h)
  exact ⟨⟨hps_of .fin ((((Relation.ReflTransGen.single .fin_nil).tail .nil_def).tail .def_ord).tail
            .ord_nc |>.tail .nc_ps), hnot_fin_Z⟩,
         ⟨hps_of .nil (((Relation.ReflTransGen.single .nil_def).tail .def_ord).tail .ord_nc
            |>.tail .nc_ps), hfin_to .nil (.single .fin_nil)⟩,
         ⟨hps_of .def_ (((Relation.ReflTransGen.single .def_ord).tail .ord_nc).tail .nc_ps),
          hfin_to .def_ ((Relation.ReflTransGen.single .fin_nil).tail .nil_def)⟩,
         ⟨hps_of .ord ((Relation.ReflTransGen.single .ord_nc).tail .nc_ps),
          hfin_to .ord (((Relation.ReflTransGen.single .fin_nil).tail .nil_def).tail .def_ord)⟩,
         ⟨hps_of .nc (.single .nc_ps),
          hfin_to .nc ((((Relation.ReflTransGen.single .fin_nil).tail .nil_def).tail .def_ord).tail
            .ord_nc)⟩,
         ⟨hnot_ps,
          hfin_to .ps (((((Relation.ReflTransGen.single .fin_nil).tail .nil_def).tail .def_ord).tail
            .ord_nc).tail .nc_ps)⟩⟩

/-- **Lemma 3.12 (`\label{ic-incomp-Z2-comm-circ}`, `ic-hier-comp-rev.tex` lines 1052–1064)**:
for every `n ≥ 2`, `\mathcal{IC}(\mathit{REG}_n^Z)` is incomparable to `\mathcal{IC}(\mathit{COMM})`
and `\mathcal{IC}(\mathit{CIRC})`. -/
theorem ic_incomp_Z2_comm_circ {n : ℕ} (hn : 2 ≤ n) :
    LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .comm) ∧
    LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .circ) := by
  have hZ2_sub : cIC (.regZ 2) ⊆ cIC (.regZ n) :=
    l_context_gramm_monoton fun _ _ _ h ↦ h.mono hn
  have hnot_circ : ¬ cIC (.regZ n) ⊆ cIC .circ := fun h ↦
    ic_comp_l2.2.2.2.2.2.1
      ((LanguageFamily.Subset.trans hZ2_sub h) AlphaL2 langL2 ic_comp_l2.2.2.2.2.1)
  have hnot_comm_Z : ¬ cIC .comm ⊆ cIC (.regZ n) := fun h ↦
    (ic_comp_l7 hn).2.2 (h (Fin n) (langL7 n) (ic_comp_l7 hn).1)
  have hcomm_circ : cIC .comm ⊆ cIC .circ := l_context_gramm_monoton Fig1Arrow.comm_circ.subset
  exact ⟨⟨fun h ↦ hnot_circ (LanguageFamily.Subset.trans h hcomm_circ), hnot_comm_Z⟩,
         ⟨hnot_circ, fun h ↦ hnot_comm_Z (LanguageFamily.Subset.trans hcomm_circ h)⟩⟩

/-! ## Lemmas 3.13 and 3.14 (`RL_n^V` relations) -/

/-- **Lemma 3.13 (`\label{ic-comp-def-V1}`, `ic-hier-comp-rev.tex` lines 1071–1096)**:
`\mathcal{IC}(\mathit{DEF}) ⊂ \mathcal{IC}(\mathit{RL}_1^V)`. -/
theorem ic_comp_def_V1 : cIC .def_ ⊂ cIC (.rlV 1) := by
  refine ⟨cIC_subset_of_sum_decomp ?_, fun h ↦ ?_⟩
  · rintro α _ L ⟨A, B, hA, hB, rfl⟩
    refine ⟨[A, ⊤ * B], ?_, by simp⟩
    intro S hS
    rcases List.mem_cons.mp hS with rfl | hS'
    · exact Language.HasRightLinearVarBound.of_finite hA
    · simp only [List.mem_singleton] at hS'; subst hS'
      exact Language.HasRightLinearVarBound.of_univ_mul_finite hB
  · have hdef_ps : cIC .def_ ⊆ cIC .ps :=
      l_context_gramm_monoton (subset_of_fig1Path
        (((Relation.ReflTransGen.single Fig1Arrow.def_ord).tail .ord_nc).tail .nc_ps))
    exact ic_comp_l1.2.2.2 ((LanguageFamily.Subset.trans h hdef_ps) AlphaL1 langL1 ic_comp_l1.1)

/-- **Lemma 3.14 (`\label{ic-incomp-V1-ord-ps-comm-circ}`, `ic-hier-comp-rev.tex`
lines 1098–1115)**:
for every `n ≥ 1`, `\mathcal{IC}(\mathit{RL}_n^V)` is incomparable to `\mathcal{IC}(\mathit{ORD})`,
`\mathcal{IC}(\mathit{NC})`, `\mathcal{IC}(\mathit{PS})`, `\mathcal{IC}(\mathit{COMM})`, and
`\mathcal{IC}(\mathit{CIRC})`. -/
theorem ic_incomp_V1_ord_ps_comm_circ {n : ℕ} (hn : 1 ≤ n) :
    LanguageFamily.Incomparable (cIC (.rlV n)) (cIC .ord) ∧
    LanguageFamily.Incomparable (cIC (.rlV n)) (cIC .nc) ∧
    LanguageFamily.Incomparable (cIC (.rlV n)) (cIC .ps) ∧
    LanguageFamily.Incomparable (cIC (.rlV n)) (cIC .comm) ∧
    LanguageFamily.Incomparable (cIC (.rlV n)) (cIC .circ) := by
  have hV1_sub : cIC (.rlV 1) ⊆ cIC (.rlV n) :=
    l_context_gramm_monoton fun _ _ _ h ↦ h.mono hn
  have hnot_ps : ¬ cIC (.rlV n) ⊆ cIC .ps := fun h ↦
    ic_comp_l1.2.2.2 ((LanguageFamily.Subset.trans hV1_sub h) AlphaL1 langL1 ic_comp_l1.1)
  have hnot_circ : ¬ cIC (.rlV n) ⊆ cIC .circ := fun h ↦
    ic_comp_l2.2.2.2.2.2.1 ((LanguageFamily.Subset.trans hV1_sub h) AlphaL2 langL2 ic_comp_l2.2.2.1)
  have hnot_ord_V : ¬ cIC .ord ⊆ cIC (.rlV n) := fun h ↦
    (ic_comp_l4 hn).2.2.2 (h AlphaAB (langL4 n) (ic_comp_l4 hn).2.1)
  have hnot_comm_V : ¬ cIC .comm ⊆ cIC (.rlV n) := fun h ↦
    (ic_comp_l4 hn).2.2.2 (h AlphaAB (langL4 n) (ic_comp_l4 hn).1)
  have hord_nc : cIC .ord ⊆ cIC .nc := l_context_gramm_monoton Fig1Arrow.ord_nc.subset
  have hnc_ps : cIC .nc ⊆ cIC .ps := l_context_gramm_monoton Fig1Arrow.nc_ps.subset
  have hcomm_circ : cIC .comm ⊆ cIC .circ := l_context_gramm_monoton Fig1Arrow.comm_circ.subset
  exact ⟨⟨fun h ↦ hnot_ps
            (LanguageFamily.Subset.trans h (LanguageFamily.Subset.trans hord_nc hnc_ps)),
          hnot_ord_V⟩,
         ⟨fun h ↦ hnot_ps (LanguageFamily.Subset.trans h hnc_ps),
           fun h ↦ hnot_ord_V (LanguageFamily.Subset.trans hord_nc h)⟩,
         ⟨hnot_ps, fun h ↦ hnot_ord_V
           (LanguageFamily.Subset.trans (LanguageFamily.Subset.trans hord_nc hnc_ps) h)⟩,
         ⟨fun h ↦ hnot_circ (LanguageFamily.Subset.trans h hcomm_circ), hnot_comm_V⟩,
         ⟨hnot_circ, fun h ↦ hnot_comm_V (LanguageFamily.Subset.trans hcomm_circ h)⟩⟩

/-! ## Figure 2, Figure 3, and Theorem 3.15 -/

/-- Nodes of the merged hierarchy in Figure 3 (`\label{ec-fig-comp}`, `ic-hier-comp-rev.tex`,
lines 1135–1152), where `reg` represents `cIC(REG) = cIC(UF)`, `mon` represents
`cIC(MON) = cIC(REG_1^Z)`, `fin` represents `cIC(RL_1^P) = cIC(FIN)`, `rlV k` represents
`cIC(RL_{k+1}^V)` (`k ≥ 0`), and `regZ2Plus k` represents `cIC(REG_{k+2}^Z)` (`k ≥ 0`). -/
inductive Fig3Entry : Type
  | fin | mon | nil | comb | def_ | suf | ord | nc | ps | comm | circ | reg
  | rlV (k : ℕ)
  | regZ2Plus (k : ℕ)
deriving DecidableEq, Repr

namespace Fig3Entry

/-- Maps a Figure 3 node to its internal contextual language family `cIC(F)`. -/
@[expose] def toFamily : Fig3Entry → LanguageFamily
  | .fin => cIC .fin
  | .mon => cIC .mon
  | .nil => cIC .nil
  | .comb => cIC .comb
  | .def_ => cIC .def_
  | .suf => cIC .suf
  | .ord => cIC .ord
  | .nc => cIC .nc
  | .ps => cIC .ps
  | .comm => cIC .comm
  | .circ => cIC .circ
  | .reg => cIC .reg
  | .rlV k => cIC (.rlV (k + 1))
  | .regZ2Plus k => cIC (.regZ (k + 2))

end Fig3Entry

/-- Solid proper-inclusion arrows depicted in Figure 3 (`\label{ec-fig-comp}`,
`ic-hier-comp-rev.tex`, lines 1153–1186). -/
inductive Fig3SolidArrow : Fig3Entry → Fig3Entry → Prop
  | fin_nil : Fig3SolidArrow .fin .nil
  | mon_comb : Fig3SolidArrow .mon .comb
  | mon_nil : Fig3SolidArrow .mon .nil
  | mon_suf : Fig3SolidArrow .mon .suf
  | nil_def : Fig3SolidArrow .nil .def_
  | mon_comm : Fig3SolidArrow .mon .comm
  | comb_def : Fig3SolidArrow .comb .def_
  | comb_regZ2 : Fig3SolidArrow .comb (.regZ2Plus 0)
  | def_ord : Fig3SolidArrow .def_ .ord
  | def_rlV1 : Fig3SolidArrow .def_ (.rlV 0)
  | nc_ps : Fig3SolidArrow .nc .ps
  | ps_reg : Fig3SolidArrow .ps .reg
  | comm_circ : Fig3SolidArrow .comm .circ
  | circ_reg : Fig3SolidArrow .circ .reg
  | suf_ps : Fig3SolidArrow .suf .ps
  | rlV_succ (k : ℕ) : Fig3SolidArrow (.rlV k) (.rlV (k + 1))
  | regZ2Plus_succ (k : ℕ) : Fig3SolidArrow (.regZ2Plus k) (.regZ2Plus (k + 1))
  | rlV_reg (k : ℕ) : Fig3SolidArrow (.rlV k) .reg
  | regZ2Plus_reg (k : ℕ) : Fig3SolidArrow (.regZ2Plus k) .reg

/-- Every solid arrow in Figure 3 is a genuine strict inclusion `X.toFamily ⊂ Y.toFamily`. -/
theorem Fig3SolidArrow.ssubset {X Y : Fig3Entry} (h : Fig3SolidArrow X Y) :
    X.toFamily ⊂ Y.toFamily := by
  cases h with
  | fin_nil =>
    refine ⟨l_context_gramm_monoton Fig1Arrow.fin_nil.subset, fun h ↦ ?_⟩
    dsimp only [Fig3Entry.toFamily] at h
    have hmon_nil : cIC .mon ⊆ cIC .nil :=
      l_context_gramm_monoton
        (LanguageFamily.Subset.trans Fig1Arrow.mon_regZ1.subset Fig1Arrow.regZ1_nil.subset)
    rw [← ic_l_P1_FIN] at h
    exact (ic_comp_l3 le_rfl).2.2
      ((LanguageFamily.Subset.trans hmon_nil h) _ _ (ic_comp_l3 le_rfl).1)
  | mon_comb =>
    refine ⟨cIC_mon_subset_cIC_comb, fun h ↦ ?_⟩
    have hmon_suf : cIC .mon ⊆ cIC .suf :=
      l_context_gramm_monoton
        (LanguageFamily.Subset.trans Fig1Arrow.mon_regZ1.subset Fig1Arrow.regZ1_suf.subset)
    exact ic_comp_l2.2.2.2.2.2.2
      ((LanguageFamily.Subset.trans h hmon_suf) AlphaL2 langL2 ic_comp_l2.2.1)
  | mon_nil =>
    refine ⟨l_context_gramm_monoton
        (LanguageFamily.Subset.trans Fig1Arrow.mon_regZ1.subset Fig1Arrow.regZ1_nil.subset),
      fun h ↦ ?_⟩
    have hfin_nil : cIC .fin ⊆ cIC .nil := l_context_gramm_monoton Fig1Arrow.fin_nil.subset
    have hmon_suf : cIC .mon ⊆ cIC .suf :=
      l_context_gramm_monoton
        (LanguageFamily.Subset.trans Fig1Arrow.mon_regZ1.subset Fig1Arrow.regZ1_suf.subset)
    exact ic_comp_l2.2.2.2.2.2.2
      ((LanguageFamily.Subset.trans (LanguageFamily.Subset.trans hfin_nil h) hmon_suf)
        AlphaL2 langL2 ic_comp_l2.1)
  | mon_suf =>
    exact ⟨l_context_gramm_monoton
        (LanguageFamily.Subset.trans Fig1Arrow.mon_regZ1.subset Fig1Arrow.regZ1_suf.subset),
      not_cIC_suf_subset_cIC_mon⟩
  | nil_def =>
    refine ⟨l_context_gramm_monoton Fig1Arrow.nil_def.subset, fun h ↦ ?_⟩
    exact not_cIC_comb_subset_cIC_nil
      (LanguageFamily.Subset.trans (l_context_gramm_monoton Fig1Arrow.comb_def.subset) h)
  | mon_comm =>
    refine ⟨l_context_gramm_monoton
        (LanguageFamily.Subset.trans Fig1Arrow.mon_regZ1.subset Fig1Arrow.regZ1_comm.subset),
      fun h ↦ ?_⟩
    have hmon_V1 : cIC .mon ⊆ cIC (.rlV 1) :=
      l_context_gramm_monoton
        (LanguageFamily.Subset.trans
          (LanguageFamily.Subset.trans Fig1Arrow.mon_regZ1.subset Fig1Arrow.regZ1_nil.subset)
          Fig1Arrow.nil_rlV1.subset)
    exact (ic_comp_l4 le_rfl).2.2.2
      ((LanguageFamily.Subset.trans h hmon_V1) AlphaAB (langL4 1) (ic_comp_l4 le_rfl).1)
  | comb_def =>
    refine ⟨l_context_gramm_monoton Fig1Arrow.comb_def.subset, fun h ↦ ?_⟩
    have hfin_def : cIC .fin ⊆ cIC .def_ :=
      l_context_gramm_monoton
        (LanguageFamily.Subset.trans Fig1Arrow.fin_nil.subset Fig1Arrow.nil_def.subset)
    exact not_cIC_fin_subset_cIC_comb (LanguageFamily.Subset.trans hfin_def h)
  | comb_regZ2 => exact ic_comp_comb_Z2
  | def_ord =>
    refine ⟨l_context_gramm_monoton Fig1Arrow.def_ord.subset, fun h ↦ ?_⟩
    exact (ic_comp_l4 le_rfl).2.2.2
      ((LanguageFamily.Subset.trans h ic_comp_def_V1.1) AlphaAB (langL4 1) (ic_comp_l4 le_rfl).2.1)
  | def_rlV1 => exact ic_comp_def_V1
  | nc_ps =>
    refine ⟨l_context_gramm_monoton Fig1Arrow.nc_ps.subset, fun h ↦ ?_⟩
    obtain ⟨L, hps, hnnc, _⟩ := exists_cIC_ps_not_nc_suf
    exact hnnc (h AlphaPS L hps)
  | ps_reg =>
    refine ⟨l_context_gramm_monoton Fig1Arrow.ps_reg.subset, fun h ↦ ?_⟩
    have hV1_reg : cIC (.rlV 1) ⊆ cIC .reg := l_context_gramm_monoton (Fig1Arrow.rlV_reg 0).subset
    exact ic_comp_l1.2.2.2 ((LanguageFamily.Subset.trans hV1_reg h) AlphaL1 langL1 ic_comp_l1.1)
  | comm_circ =>
    exact ⟨l_context_gramm_monoton Fig1Arrow.comm_circ.subset, not_cIC_circ_subset_cIC_comm⟩
  | circ_reg =>
    refine ⟨l_context_gramm_monoton Fig1Arrow.circ_reg.subset, fun h ↦ ?_⟩
    have hV1_reg : cIC (.rlV 1) ⊆ cIC .reg := l_context_gramm_monoton (Fig1Arrow.rlV_reg 0).subset
    exact ic_comp_l2.2.2.2.2.2.1
      ((LanguageFamily.Subset.trans hV1_reg h) AlphaL2 langL2 ic_comp_l2.2.2.1)
  | suf_ps =>
    refine ⟨l_context_gramm_monoton Fig1Arrow.suf_ps.subset, fun h ↦ ?_⟩
    obtain ⟨L, hps, _, hnsuf⟩ := exists_cIC_ps_not_nc_suf
    exact hnsuf (h AlphaPS L hps)
  | rlV_succ k =>
    refine ⟨l_context_gramm_monoton (Fig1Arrow.rlV_succ k).subset, fun h ↦ ?_⟩
    exact (ic_comp_l4 (Nat.succ_pos k)).2.2.2
      (h AlphaAB (langL4 (k + 1)) (ic_comp_l4 (Nat.succ_pos k)).2.2.1)
  | regZ2Plus_succ k =>
    refine ⟨l_context_gramm_monoton (Fig1Arrow.regZ_succ (k + 1)).subset, fun h ↦ ?_⟩
    have hk2 : 2 ≤ k + 2 := by omega
    exact (ic_comp_l7 hk2).2.2 (h (Fin (k + 2)) (langL7 (k + 2)) (ic_comp_l7 hk2).2.1)
  | rlV_reg k =>
    refine ⟨l_context_gramm_monoton (Fig1Arrow.rlV_reg k).subset, fun h ↦ ?_⟩
    have hVk1_reg : cIC (.rlV (k + 2)) ⊆ cIC .reg :=
      l_context_gramm_monoton (Fig1Arrow.rlV_reg (k + 1)).subset
    exact (ic_comp_l4 (Nat.succ_pos k)).2.2.2
      ((LanguageFamily.Subset.trans hVk1_reg h) AlphaAB (langL4 (k +
        1)) (ic_comp_l4 (Nat.succ_pos k)).2.2.1)
  | regZ2Plus_reg k =>
    refine ⟨l_context_gramm_monoton (Fig1Arrow.regZ_reg k).subset, fun h ↦ ?_⟩
    have hk2 : 2 ≤ k + 2 := by omega
    have hZk1_reg : cIC (.regZ (k + 3)) ⊆ cIC .reg :=
      l_context_gramm_monoton (Fig1Arrow.regZ_reg (k + 1)).subset
    exact (ic_comp_l7 hk2).2.2
      ((LanguageFamily.Subset.trans hZk1_reg h) (Fin (k + 2)) (langL7 (k + 2)) (ic_comp_l7 hk2).2.1)

/-- Resource-hierarchy proper inclusions from the right-hand diagram of Figure 2
(`\label{ic-fig-sep}`, `ic-hier-comp-rev.tex`, lines 598–633):
1. `cIC(RL_n^P) ⊂ cIC(RL_{n+1}^P)` (`n ≥ 1`),
2. `cIC(RL_{2n}^P) ⊂ cIC(RL_n^V)` (`n ≥ 1`),
3. `cIC(REG_n^Z) ⊂ cIC(RL_n^V)` (`n ≥ 1`),
4. `cIC(REG_1^Z) ⊂ cIC(REG_2^Z)`. -/
theorem fig2_resource_ssubsets :
    (∀ n ≥ 1, cIC (.rlP n) ⊂ cIC (.rlP (n + 1))) ∧
    (∀ n ≥ 1, cIC (.rlP (2 * n)) ⊂ cIC (.rlV n)) ∧
    (∀ n ≥ 1, cIC (.regZ n) ⊂ cIC (.rlV n)) ∧
    cIC (.regZ 1) ⊂ cIC (.regZ 2) := by
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · refine ⟨l_context_gramm_monoton fun _ _ _ h ↦ h.mono (Nat.le_succ n), fun h ↦ ?_⟩
    exact (ic_comp_l3 hn).2.2 (h _ _ (ic_comp_l3 hn).2.1)
  · refine ⟨l_context_gramm_monoton fun _ _ _ h ↦ h.hasRightLinearVarBound_of_two_mul hn,
      fun h ↦ ?_⟩
    have h2n : 1 ≤ 2 * n := by omega
    have hmon_Vn : cIC .mon ⊆ cIC (.rlV n) :=
      l_context_gramm_monoton fun _ _ _ hm ↦
        (hm.hasDFAStateBound_one.isNilpotent_of_le_one.hasRightLinearVarBound_one).mono hn
    exact (ic_comp_l3 h2n).2.2 ((LanguageFamily.Subset.trans hmon_Vn h) _ _ (ic_comp_l3 h2n).1)
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [← ic_comp_mon_Z1]
      exact LanguageFamily.Subset.trans_ssubset (l_context_gramm_monoton
        (LanguageFamily.Subset.trans
          (LanguageFamily.Subset.trans Fig1Arrow.mon_regZ1.subset Fig1Arrow.regZ1_nil.subset)
          Fig1Arrow.nil_def.subset)) ic_comp_def_V1
    · refine ⟨l_context_gramm_monoton fun _ _ _ h ↦ h.hasRightLinearVarBound, fun h ↦ ?_⟩
      have hfin_Vn : cIC .fin ⊆ cIC (.rlV n) :=
        l_context_gramm_monoton fun _ _ _ hf ↦
          (Language.HasRightLinearVarBound.of_finite hf).mono hn
      exact (ic_comp_l6 hn2).2 ((LanguageFamily.Subset.trans hfin_Vn h) _ _ (ic_comp_l6 hn2).1)
  · rw [← ic_comp_mon_Z1]
    exact LanguageFamily.SSubset.trans
      Fig3SolidArrow.mon_comb.ssubset Fig3SolidArrow.comb_regZ2.ssubset

/-- **Theorem 3.15 (`\label{th-ec-comp}`, `ic-hier-comp-rev.tex` lines 1121–1125)** and Figure 3:
1. All three family equalities (`cIC(REG) = cIC(UF)`, `cIC(MON) = cIC(REG_1^Z)`,
   `cIC(RL_1^P) = cIC(FIN)`) hold.
2. The dashed inclusion `cIC(ORD) ⊆ cIC(NC)` holds.
3. Every solid arrow `Fig3SolidArrow X Y` in Figure 3 holds as a proper inclusion
   `X.toFamily ⊂ Y.toFamily`.
4. All merged incomparabilities of Lemmas 3.8, 3.11, 3.12, and 3.14 hold. -/
theorem th_ec_comp :
    (cIC .reg = cIC .uf ∧ cIC .mon = cIC (.regZ 1) ∧ cIC (.rlP 1) = cIC .fin) ∧
    cIC .ord ⊆ cIC .nc ∧
    (∀ {X Y : Fig3Entry}, Fig3SolidArrow X Y → X.toFamily ⊂ Y.toFamily) ∧
    (∀ n ≥ 2,
      LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .mon) ∧
      LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .nil) ∧
      LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .comb) ∧
      LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .def_) ∧
      LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .ord) ∧
      LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .nc) ∧
      LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .ps) ∧
      LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .suf) ∧
      LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .comm) ∧
      LanguageFamily.Incomparable (cIC (.rlP n)) (cIC .circ)) ∧
    (∀ n ≥ 2,
      LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .fin) ∧
      LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .nil) ∧
      LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .def_) ∧
      LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .ord) ∧
      LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .nc) ∧
      LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .ps) ∧
      LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .comm) ∧
      LanguageFamily.Incomparable (cIC (.regZ n)) (cIC .circ)) ∧
    (∀ n ≥ 1,
      LanguageFamily.Incomparable (cIC (.rlV n)) (cIC .ord) ∧
      LanguageFamily.Incomparable (cIC (.rlV n)) (cIC .nc) ∧
      LanguageFamily.Incomparable (cIC (.rlV n)) (cIC .ps) ∧
      LanguageFamily.Incomparable (cIC (.rlV n)) (cIC .comm) ∧
      LanguageFamily.Incomparable (cIC (.rlV n)) (cIC .circ)) :=
  ⟨⟨cIC_reg_eq_cIC_uf, ic_comp_mon_Z1, ic_l_P1_FIN⟩,
   l_context_gramm_monoton Fig1Arrow.ord_nc.subset,
   fun h ↦ h.ssubset,
   fun _ hn ↦ ic_incomp_P2_mon_ps_circ hn,
   fun _ hn ↦
     let h1 := ic_incomp_Z2_fin_ps hn
     let h2 := ic_incomp_Z2_comm_circ hn
     ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, h2.1, h2.2⟩,
   fun _ hn ↦ ic_incomp_V1_ord_ps_comm_circ hn⟩

/-- Non-degenerate joint non-vacuity witness for internal contextual grammars and the merged
hierarchy: `grammarL1` over the 5-letter alphabet `AlphaL1` generates an infinite non-universal
language in `cIC(RL_1^V) ∩ cIC(RL_2^P) ∩ cIC(REG_2^Z)` outside `cIC(PS)`. -/
theorem nonvacuity_contextual_hierarchy :
    ∃ (G : ContextualGrammar AlphaL1 (.rlV 1)),
      (G.internalLanguage : Set (List AlphaL1)).Infinite ∧
      G.internalLanguage ≠ ⊤ ∧
      (cIC (.rlP 2)).mem AlphaL1 G.internalLanguage ∧
      (cIC (.regZ 2)).mem AlphaL1 G.internalLanguage ∧
      ¬ (cIC .ps).mem AlphaL1 G.internalLanguage := by
  classical
  obtain ⟨G, hG⟩ := ic_comp_l1.1
  refine ⟨G, ?_, ?_, hG.symm ▸ ic_comp_l1.2.1, hG.symm ▸ ic_comp_l1.2.2.1,
    hG.symm ▸ ic_comp_l1.2.2.2⟩
  · intro hfin
    have hfin_ps : cIC .fin ⊆ cIC .ps :=
      l_context_gramm_monoton (subset_of_fig1Path
        (((((Relation.ReflTransGen.single Fig1Arrow.fin_nil).tail .nil_def).tail .def_ord).tail
          .ord_nc).tail .nc_ps))
    have hmem_fin : (cIC .fin).mem AlphaL1 G.internalLanguage := by
      refine ⟨{ pairs := [], axioms := hfin.toFinset }, le_antisymm ?_ ?_⟩
      · rintro w ⟨x, hx, hd⟩
        cases hd with
        | refl => exact hfin.mem_toFinset.mp hx
        | tail _ hs => obtain ⟨_, hsp, _⟩ := hs; cases hsp
      · intro w hw
        exact ContextualGrammar.axiom_mem_internalLanguage _ (hfin.mem_toFinset.mpr hw)
    exact ic_comp_l1.2.2.2 (hG ▸ hfin_ps AlphaL1 G.internalLanguage hmem_fin)
  · intro htop
    have hmon_ps : cIC .mon ⊆ cIC .ps :=
      l_context_gramm_monoton (subset_of_fig1Path
        (((Relation.ReflTransGen.single Fig1Arrow.mon_regZ1).tail .regZ1_suf).tail .suf_ps))
    let G_top : ContextualGrammar AlphaL1 .mon :=
      { pairs := [{ subalphabet := Finset.univ, selLang := ⊤, sel_mem := rfl,
                    contexts := Finset.univ.image fun ch : AlphaL1 ↦ ([ch], []),
                    contexts_nonempty := fun _ h ↦ by
                      obtain ⟨ch, _, rfl⟩ := Finset.mem_image.mp h
                      exact Or.inl (by simp) }]
        axioms := {[]} }
    have hw_all : ∀ w : List AlphaL1, w ∈ G_top.internalLanguage := by
      intro w
      induction w with
      | nil => exact G_top.axiom_mem_internalLanguage (Finset.mem_singleton_self _)
      | cons ch w ih =>
        exact G_top.step_mem_internalLanguage ih
          ⟨G_top.pairs[0]'(by simp [G_top]), by simp [G_top], [], w, [], ([ch], []),
            Finset.mem_image.mpr ⟨ch, Finset.mem_univ ch, rfl⟩,
            (by simp : w = [] ++ w ++ []),
            ⟨w.map fun x ↦ ⟨x, Finset.mem_univ x⟩, trivial,
              by rw [List.map_map]; exact List.map_id w⟩,
            by simp⟩
    have hmem_mon : (cIC .mon).mem AlphaL1 ⊤ :=
      ⟨G_top, le_antisymm (fun _ _ ↦ trivial) fun w _ ↦ hw_all w⟩
    exact ic_comp_l1.2.2.2 (hG ▸ htop ▸ hmon_ps AlphaL1 ⊤ hmem_mon)

end Papers.arxiv_2309_08724
