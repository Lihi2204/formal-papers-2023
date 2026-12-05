module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "Reflection Representations
   of Coxeter Groups and Homology of Coxeter Graphs", arXiv:2306.12846v2,
   https://arxiv.org/abs/2306.12846v2, DOI: https://doi.org/10.1007/s10468-023-10242-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12846.GeneralClassification
public import Papers.arxiv_2306_12846.FiniteDecomposition
public import PaperLib.RepresentationTheory.Character.Filtration

import PaperLib.RepresentationTheory.Symmetric.ModularAugmentation
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Directed Reducibility and Equivalence-Class Subquotients (`m_{rt} = ∞` Allowed)

Formalizes Subsection 5.3 of Hongsheng Hu, *"Reflection Representations of Coxeter Groups and
Homology of Coxeter Graphs"* (`arXiv:2306.12846`), permitting `M r t = 0` (`m_{rt} = ∞`):

* Directed edge relation `genArrow` (`r → t`),
  `genArrow_iff_dihedralCoeff_ne_zero`, Equation `(5.4)` (`single_mem_of_genArrow`), preorder
  `genLE` (`t ⪯ r`), and mutual-reachability equivalence `genEquiv` (`genEquivSetoid`).
* **Corollary 5.4** (`genSubrep_le_invariants_of_lt_top`,
  `isCoatom_invariants_genGGRRep_of_forall_genEquiv`, `genDownSubrep`, `genStrictDownSubrep`,
  `genClassSubquotient`, `isIrreducible_or_invariants_maximal_genClassSubquotient`, and
  `isIndecomposableRep_genClassSubquotient`): structure of strongly connected components and
  equivalence-class subquotients of `genGGRRep cs c`.
* **Example 5.5** (`example55CoxeterMatrix`, `example55GenCoeff`, `example55Subrep`): four-vertex
  square Coxeter system with two directed infinite edges and a two-dimensional proper
  subrepresentation with nontrivial `W`-action.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

private lemma cos_pos_of_two_mul_lt_gen {k m : ℕ} (hkm : 2 * k < m) :
    0 < Real.cos ((k : ℝ) * Real.pi / m) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine Real.cos_pos_of_mem_Ioo
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)) (by positivity), ?_⟩
  rw [div_lt_div_iff₀ hm zero_lt_two]
  have : (2 * k : ℝ) < m := by exact_mod_cast hkm
  nlinarith [Real.pi_pos]

/-! ### Directed Edges, Preorder, Equivalence, and Propagation -/

section DirectedPreorder

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Directed edge relation `r → t` associated to a general dihedral shape `sh : GenGGRShape M`:
when `δ_{rt} = ϱ_t^r` (`infTR`), the edge is oriented `r → t`; when `δ_{rt} = ϱ_r^t` (`infRT`),
it is oriented `t → r`; and for all other edges of `sh.assocGraph`, both directions hold. -/
def genArrow (sh : GenGGRShape M) (r t : B) : Prop :=
  (∃ (hrt : r ≠ t) (hm : M r t = 0), sh.δ hrt = .infTR hm) ∨
    (sh.assocGraph.Adj r t ∧
      ∀ (hrt : r ≠ t) (hm : M r t = 0), sh.δ hrt ≠ .infRT hm ∧ sh.δ hrt ≠ .infTR hm)

theorem genArrow_def (sh : GenGGRShape M) (r t : B) :
    genArrow sh r t ↔
      (∃ (hrt : r ≠ t) (hm : M r t = 0), sh.δ hrt = .infTR hm) ∨
        (sh.assocGraph.Adj r t ∧
          ∀ (hrt : r ≠ t) (hm : M r t = 0), sh.δ hrt ≠ .infRT hm ∧ sh.δ hrt ≠ .infTR hm) :=
  Iff.rfl

@[simp]
theorem not_genArrow_self (sh : GenGGRShape M) (r : B) : ¬ genArrow sh r r := by
  rintro (⟨h, _, _⟩ | ⟨hadj, _⟩) <;> [exact h rfl; exact hadj.ne rfl]

theorem ne_of_genArrow {sh : GenGGRShape M} {r t : B} (h : genArrow sh r t) : r ≠ t := by
  rintro rfl; exact not_genArrow_self sh r h

theorem genArrow_of_infTR (sh : GenGGRShape M) {r t : B} (hrt : r ≠ t) {hm : M r t = 0}
    (hδ : sh.δ hrt = .infTR hm) : genArrow sh r t :=
  Or.inl ⟨hrt, hm, hδ⟩

theorem genArrow_symm_of_infRT (sh : GenGGRShape M) {r t : B} (hrt : r ≠ t) {hm : M r t = 0}
    (hδ : sh.δ hrt = .infRT hm) : genArrow sh t r := by
  refine Or.inl ⟨hrt.symm, (M.symmetric r t).symm.trans hm, ?_⟩
  rw [sh.δ_symm hrt, hδ, GenDihedralParam.swap_infRT, GenDihedralParam.cast_infTR]

theorem not_genArrow_of_infRT (sh : GenGGRShape M) {r t : B} (hrt : r ≠ t) {hm : M r t = 0}
    (hδ : sh.δ hrt = .infRT hm) : ¬ genArrow sh r t := by
  rintro (⟨hrt', _, htr⟩ | ⟨_, hall⟩)
  · rw [Subsingleton.elim hrt' hrt] at htr; cases hδ.symm.trans htr
  · exact (hall hrt hm).1 hδ

/-- `genArrow sh r t` holds if and only if `t ≠ r` and `dihedralCoeff (sh.δ htr) ≠ 0`, i.e., the
simple reflection `t` moves `α_r` by a nonzero multiple of `α_t`. -/
theorem genArrow_iff_dihedralCoeff_ne_zero (sh : GenGGRShape M) {r t : B} :
    genArrow sh r t ↔ ∃ htr : t ≠ r, dihedralCoeff (sh.δ htr) ≠ 0 := by
  by_cases hrt_eq : r = t
  · subst hrt_eq; simp
  · have hrt : r ≠ t := hrt_eq
    have htr : t ≠ r := hrt.symm
    have hsymm : ∀ h : t ≠ r, dihedralCoeff (sh.δ h) = dihedralCoeff (sh.δ hrt).swap := fun h ↦ by
      rw [Subsingleton.elim h htr, dihedralCoeff_δ_symm sh hrt]
    cases hδ : sh.δ hrt with
    | fin hm k hk hkm =>
      have hadj_iff : sh.assocGraph.Adj r t ↔ 2 * k < M r t := by
        rw [sh.assocGraph_adj_iff]
        refine ⟨fun ⟨h, hnot⟩ ↦ ?_, fun hlt ↦ ⟨hrt, ?_⟩⟩
        · have hne : 2 * k ≠ M r t := fun heq ↦
            hnot (Or.inl ⟨hm, k, hk, hkm, (congrArg sh.δ (Subsingleton.elim h hrt)).trans hδ, heq⟩)
          omega
        · rintro (⟨hm', k', _, _, hfin, h2k⟩ | ⟨hm0, _⟩)
          · have hfin' := hδ.symm.trans hfin; cases hfin'; omega
          · exact hm hm0
      constructor
      · rintro (⟨_, hm0, _⟩ | ⟨hadj, _⟩)
        · exact absurd hm0 hm
        · refine ⟨htr, ?_⟩
          rw [hsymm htr, hδ, GenDihedralParam.swap_fin, dihedralCoeff_fin]
          exact mul_ne_zero two_ne_zero
            (Complex.ofReal_ne_zero.mpr (cos_pos_of_two_mul_lt_gen (hadj_iff.mp hadj)).ne')
      · rintro ⟨h, hd⟩
        rw [hsymm h, hδ, GenDihedralParam.swap_fin, dihedralCoeff_fin] at hd
        have hlt : 2 * k < M r t := by
          by_contra hge
          have h2k : 2 * (k : ℝ) = M r t := by exact_mod_cast (by omega : 2 * k = M r t)
          have hm0 : (M r t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
          have hang : (k : ℝ) * Real.pi / M r t = Real.pi / 2 := by field_simp; linarith
          rw [hang, Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero] at hd
          exact hd rfl
        exact Or.inr ⟨hadj_iff.mpr hlt, fun _ hm0 ↦ absurd hm0 hm⟩
    | infRT hm =>
      refine ⟨fun h ↦ absurd h (not_genArrow_of_infRT sh hrt hδ), ?_⟩
      rintro ⟨h, hd⟩
      rw [hsymm h, hδ, GenDihedralParam.swap_infRT, dihedralCoeff_infTR] at hd
      exact absurd rfl hd
    | infTR hm =>
      refine ⟨fun _ ↦ ⟨htr, ?_⟩, fun _ ↦ genArrow_of_infTR sh hrt hδ⟩
      rw [hsymm htr, hδ, GenDihedralParam.swap_infTR, dihedralCoeff_infRT]
      exact one_ne_zero
    | infZ hm z =>
      have hadj_iff : sh.assocGraph.Adj r t ↔ z ≠ 0 := by
        rw [sh.assocGraph_adj_iff]
        refine ⟨fun ⟨h, hnot⟩ hz ↦
          hnot (Or.inr ⟨hm, (congrArg sh.δ (Subsingleton.elim h hrt)).trans (hz ▸ hδ)⟩),
          fun hz ↦ ⟨hrt, ?_⟩⟩
        rintro (⟨hm', _⟩ | ⟨_, hz0⟩)
        · exact hm' hm
        · have hz0' := hδ.symm.trans hz0; cases hz0'; exact hz rfl
      constructor
      · rintro (⟨h, _, htr'⟩ | ⟨hadj, _⟩)
        · have htr'' := (hδ.symm.trans (congrArg sh.δ (Subsingleton.elim h hrt)).symm).trans htr'
          cases htr''
        · refine ⟨htr, ?_⟩
          rw [hsymm htr, hδ, GenDihedralParam.swap_infZ, dihedralCoeff_infZ]
          exact (canonicalSqrt_ne_zero_iff z).mpr (hadj_iff.mp hadj)
      · rintro ⟨h, hd⟩
        rw [hsymm h, hδ, GenDihedralParam.swap_infZ, dihedralCoeff_infZ,
          canonicalSqrt_ne_zero_iff] at hd
        refine Or.inr ⟨hadj_iff.mpr hd, fun h' _ ↦ ?_⟩
        have hδ' := (congrArg sh.δ (Subsingleton.elim h' hrt)).trans hδ
        rw [hδ']
        exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩

/-- Two vertices are adjacent in `sh.assocGraph` if and only if at least one orientation
`genArrow sh r t` or `genArrow sh t r` holds. -/
theorem assocGraph_adj_iff_genArrow_or (sh : GenGGRShape M) {r t : B} :
    sh.assocGraph.Adj r t ↔ genArrow sh r t ∨ genArrow sh t r := by
  rw [genArrow_iff_dihedralCoeff_ne_zero, genArrow_iff_dihedralCoeff_ne_zero]
  refine ⟨fun hadj ↦ ?_, ?_⟩
  · rcases sh.dihedralCoeff_ne_zero_or_swap_ne_zero_of_adj hadj with h1 | h2
    · exact Or.inr ⟨hadj.ne, h1⟩
    · exact Or.inl ⟨hadj.ne.symm, h2⟩
  · rintro (⟨htr, hd⟩ | ⟨hrt, hd⟩) <;> by_contra hnadj
    · exact hd (sh.dihedralCoeff_eq_zero_of_not_adj htr (fun h ↦ hnadj h.symm))
    · exact hd (sh.dihedralCoeff_eq_zero_of_not_adj hrt hnadj)

/-- If `genArrow c.toGenGGRShape r t` (`r → t`), then any subrepresentation of `genGGRRep cs c`
containing `α_r = Finsupp.single r 1` also contains `α_t = Finsupp.single t 1`. -/
theorem single_mem_of_genArrow (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    {U : Subrepresentation (genGGRRep cs c)} {r t : B}
    (h : genArrow c.toGenGGRShape r t) (hr : Finsupp.single r (1 : ℂ) ∈ U) :
    Finsupp.single t (1 : ℂ) ∈ U := by
  obtain ⟨htr, hd⟩ := (genArrow_iff_dihedralCoeff_ne_zero c.toGenGGRShape).mp h
  have hact : genGGRRep cs c (cs.simple t) (Finsupp.single r 1) ∈ U.toSubmodule :=
    U.apply_mem_toSubmodule (cs.simple t) hr
  rw [genGGRRep_simple, genSimpleEnd_single_of_ne c htr] at hact
  have hsub : (((c.a t r : ℂ) / (c.a r t : ℂ)) * dihedralCoeff (c.δ htr)) •
      Finsupp.single t (1 : ℂ) ∈ U.toSubmodule := by
    simpa [add_sub_cancel_left] using U.toSubmodule.sub_mem hact hr
  have hsc : ((c.a t r : ℂ) / (c.a r t : ℂ)) * dihedralCoeff (c.δ htr) ≠ 0 :=
    mul_ne_zero (div_ne_zero (Units.ne_zero _) (Units.ne_zero _)) hd
  exact (U.toSubmodule.smul_mem_iff hsc).mp hsub

/-- Preorder `t ⪯ r` on `B` meaning there is a directed path `r = s_n → ⋯ → s_1 = t` with respect
to `genArrow sh`. -/
def genLE (sh : GenGGRShape M) (t r : B) : Prop :=
  Relation.ReflTransGen (genArrow sh) r t

theorem genLE_def (sh : GenGGRShape M) (t r : B) :
    genLE sh t r ↔ Relation.ReflTransGen (genArrow sh) r t := Iff.rfl

@[refl, simp]
theorem genLE_refl (sh : GenGGRShape M) (r : B) : genLE sh r r :=
  Relation.ReflTransGen.refl

theorem genLE_of_genArrow {sh : GenGGRShape M} {r t : B} (h : genArrow sh r t) :
    genLE sh t r :=
  Relation.ReflTransGen.single h

theorem genLE_trans {sh : GenGGRShape M} {s t r : B}
    (hst : genLE sh s t) (htr : genLE sh t r) : genLE sh s r :=
  Relation.ReflTransGen.trans htr hst

/-- Bundled `Preorder B` structure induced by `genLE sh`. -/
@[instance_reducible]
def genLEPreorder (sh : GenGGRShape M) : Preorder B where
  le := genLE sh
  le_refl := genLE_refl sh
  le_trans _ _ _ := genLE_trans

/-- Propagation along `genLE`: if `t ⪯ r` (`genLE c.toGenGGRShape t r`) and `α_r ∈ U`, then
`α_t ∈ U`. -/
theorem single_mem_of_genLE (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    {U : Subrepresentation (genGGRRep cs c)} {t r : B}
    (hle : genLE c.toGenGGRShape t r) (hr : Finsupp.single r (1 : ℂ) ∈ U) :
    Finsupp.single t (1 : ℂ) ∈ U := by
  rw [genLE_def] at hle
  induction hle with
  | refl => exact hr
  | tail _ hab ih => exact single_mem_of_genArrow cs c hab ih

/-- Mutual reachability equivalence `r ≈ t` associated to the preorder `genLE sh`. -/
def genEquiv (sh : GenGGRShape M) (r t : B) : Prop :=
  genLE sh r t ∧ genLE sh t r

@[simp]
theorem genEquiv_iff (sh : GenGGRShape M) (r t : B) :
    genEquiv sh r t ↔ genLE sh r t ∧ genLE sh t r := Iff.rfl

@[refl]
theorem genEquiv_refl (sh : GenGGRShape M) (r : B) : genEquiv sh r r :=
  ⟨genLE_refl sh r, genLE_refl sh r⟩

@[symm]
theorem genEquiv_symm {sh : GenGGRShape M} {r t : B} (h : genEquiv sh r t) :
    genEquiv sh t r := ⟨h.2, h.1⟩

@[trans]
theorem genEquiv_trans {sh : GenGGRShape M} {r s t : B}
    (hrs : genEquiv sh r s) (hst : genEquiv sh s t) : genEquiv sh r t :=
  ⟨genLE_trans hrs.1 hst.1, genLE_trans hst.2 hrs.2⟩

/-- Equivalence relation on `B` bundling `genEquiv sh`. -/
def genEquivSetoid (sh : GenGGRShape M) : Setoid B where
  r := genEquiv sh
  iseqv := ⟨genEquiv_refl sh, genEquiv_symm, genEquiv_trans⟩

@[simp]
theorem genEquivSetoid_rel (sh : GenGGRShape M) (r t : B) :
    (genEquivSetoid sh).r r t ↔ genEquiv sh r t := Iff.rfl

/-! ### Strongly Connected Case and Equivalence-Class Subquotients -/

theorem not_fixed_genGGRRep_simple_single (cs : CoxeterSystem M W) (c : GenGGRCoeff M) (s : B) :
    genGGRRep cs c (cs.simple s) (Finsupp.single s 1) ≠ Finsupp.single s 1 := by
  intro hfix
  rw [genGGRRep_simple, genSimpleEnd_single_self] at hfix
  have h1 := congrArg (fun f : B →₀ ℂ ↦ f s) hfix
  simp at h1; norm_num at h1

/-- If all elements of `B` are equivalent under `genEquiv c.toGenGGRShape`, then `W` acts
trivially on every proper subrepresentation `U < ⊤` of `genGGRRep cs c`. -/
theorem genSubrep_le_invariants_of_lt_top (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (heqv : ∀ r t : B, genEquiv c.toGenGGRShape r t)
    {U : Subrepresentation (genGGRRep cs c)} (hU : U < ⊤) :
    U ≤ invariantsSubrepresentation (genGGRRep cs c) := by
  by_contra hnot
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, invariantsSubrepresentation_toSubmodule,
    IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨v, hvU, hvInv⟩ := hnot
  rw [Representation.mem_invariants_iff_of_closure_eq_top _ cs.subgroupClosure_range_simple]
    at hvInv
  push Not at hvInv; obtain ⟨_, ⟨s, rfl⟩, hs_ne⟩ := hvInv
  have hsU : Finsupp.single s (1 : ℂ) ∈ U :=
    (isReflectionAt_genGGRRep_simple cs c s).alpha_mem_of_not_fixed
      (U.apply_mem_toSubmodule (cs.simple s)) hvU hs_ne
  refine hU.ne (Subrepresentation.toSubmodule_injective ?_)
  rw [Subrepresentation.toSubmodule_top]
  refine le_antisymm le_top ?_
  rw [← Finsupp.supported_univ, Finsupp.supported_eq_span_single ℂ (Set.univ : Set B)]
  exact Submodule.span_le.mpr
    (by rintro _ ⟨t, -, rfl⟩; exact single_mem_of_genLE cs c (heqv t s).1 hsU)

/-- When `B` is nonempty and all elements of `B` are `genEquiv`-equivalent,
`invariantsSubrepresentation (genGGRRep cs c)` is a coatom in the subrepresentation lattice. -/
theorem isCoatom_invariants_genGGRRep_of_forall_genEquiv [Nonempty B]
    (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (heqv : ∀ r t : B, genEquiv c.toGenGGRShape r t) :
    IsCoatom (invariantsSubrepresentation (genGGRRep cs c)) := by
  obtain ⟨s⟩ := ‹Nonempty B›
  refine ⟨fun htop ↦ not_fixed_genGGRRep_simple_single cs c s
    ((mem_invariantsSubrepresentation (genGGRRep cs c) _).mp
      (by change Finsupp.single s 1 ∈ (invariantsSubrepresentation (genGGRRep cs c)).toSubmodule
          rw [htop, Subrepresentation.toSubmodule_top]; exact Submodule.mem_top) (cs.simple s)),
    fun U hlt ↦ by_contra fun hUtop ↦
      hlt.not_ge (genSubrep_le_invariants_of_lt_top cs c heqv (lt_top_iff_ne_top.mpr hUtop))⟩

/-- When `B` is nonempty and all elements of `B` are `genEquiv`-equivalent, the quotient of
`genGGRRep cs c` by its `W`-invariant subrepresentation is irreducible. -/
theorem isIrreducible_quotient_invariants_genGGRRep_of_forall_genEquiv [Nonempty B]
    (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (heqv : ∀ r t : B, genEquiv c.toGenGGRShape r t) :
    (invariantsSubrepresentation (genGGRRep cs c)).quotient.IsIrreducible :=
  (Subrepresentation.isIrreducible_quotient_iff_isCoatom _).mpr
    (isCoatom_invariants_genGGRRep_of_forall_genEquiv cs c heqv)

/-- When `B` is nonempty, all elements of `B` are `genEquiv`-equivalent, and `genGGRRep cs c` is
reducible, `invariantsSubrepresentation (genGGRRep cs c)` is its unique maximal proper
subrepresentation and the quotient is irreducible. -/
theorem invariants_genGGRRep_maximal_of_not_isIrreducible [Nonempty B]
    (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (heqv : ∀ r t : B, genEquiv c.toGenGGRShape r t)
    (hred : ¬ (genGGRRep cs c).IsIrreducible) :
    ⊥ < invariantsSubrepresentation (genGGRRep cs c) ∧
      invariantsSubrepresentation (genGGRRep cs c) < ⊤ ∧
      (∀ U : Subrepresentation (genGGRRep cs c),
        U < ⊤ → U ≤ invariantsSubrepresentation (genGGRRep cs c)) ∧
      (invariantsSubrepresentation (genGGRRep cs c)).quotient.IsIrreducible := by
  have hcoatom := isCoatom_invariants_genGGRRep_of_forall_genEquiv cs c heqv
  have hbot_lt : ⊥ < invariantsSubrepresentation (genGGRRep cs c) :=
    (eq_bot_or_bot_lt _).resolve_left fun hbot ↦ hred ⟨fun U ↦ (eq_or_ne U ⊤).symm.imp
      (fun hU ↦ le_bot_iff.mp (hbot ▸
        genSubrep_le_invariants_of_lt_top cs c heqv (lt_top_iff_ne_top.mpr hU))) id⟩
  exact ⟨hbot_lt, lt_top_iff_ne_top.mpr hcoatom.1,
    fun U hU ↦ genSubrep_le_invariants_of_lt_top cs c heqv hU,
    isIrreducible_quotient_invariants_genGGRRep_of_forall_genEquiv cs c heqv⟩

/-- When `B` is nonempty and all elements of `B` are `genEquiv`-equivalent, `genGGRRep cs c` is
indecomposable. -/
theorem isIndecomposableRep_genGGRRep_of_forall_genEquiv [Nonempty B]
    (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (heqv : ∀ r t : B, genEquiv c.toGenGGRShape r t) :
    IsIndecomposableRep (genGGRRep cs c) := by
  rw [isIndecomposableRep_iff]
  refine ⟨inferInstance, fun U₁ U₂ hU ↦ ?_⟩
  by_contra hne; push Not at hne
  have h1 := genSubrep_le_invariants_of_lt_top cs c heqv
    (lt_top_iff_ne_top.mpr fun h ↦ hne.2 (eq_bot_of_top_isCompl (h ▸ hU)))
  have h2 := genSubrep_le_invariants_of_lt_top cs c heqv
    (lt_top_iff_ne_top.mpr fun h ↦ hne.1 (eq_bot_of_top_isCompl (h ▸ hU.symm)))
  exact (isCoatom_invariants_genGGRRep_of_forall_genEquiv cs c heqv).1
    (top_unique (hU.codisjoint.top_le.trans (sup_le h1 h2)))

/-- Any subset `S : Set B` closed under outgoing `genArrow` edges spans a `W`-subrepresentation
`Finsupp.supported ℂ ℂ S` of `genGGRRep cs c`. -/
def genClosedSubrep (cs : CoxeterSystem M W) (c : GenGGRCoeff M) (S : Set B)
    (hS : ∀ r ∈ S, ∀ t : B, genArrow c.toGenGGRShape r t → t ∈ S) :
    Subrepresentation (genGGRRep cs c) where
  toSubmodule := Finsupp.supported ℂ ℂ S
  apply_mem_toSubmodule w v hv := by
    refine cs.simple_induction
      (p := fun y ↦ ∀ z ∈ Finsupp.supported ℂ ℂ S,
        genGGRRep cs c y z ∈ Finsupp.supported ℂ ℂ S) w
      (fun u z hz ↦ ?_) (fun z hz ↦ by simpa using hz)
      (fun w₁ w₂ h₁ h₂ z hz ↦ by rw [map_mul, mul_apply_eq_comp]; exact h₁ _ (h₂ z hz)) v hv
    rw [Finsupp.supported_eq_span_single] at hz ⊢
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun a _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ a ha) hz
    rintro _ ⟨s, hs, rfl⟩; rw [genGGRRep_simple]
    by_cases hus : u = s
    · subst hus; rw [genSimpleEnd_single_self]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨u, hs, rfl⟩)
    · rw [genSimpleEnd_single_of_ne c hus]
      by_cases hd : dihedralCoeff (c.δ hus) = 0
      · rw [hd, mul_zero, zero_smul, add_zero]; exact Submodule.subset_span ⟨s, hs, rfl⟩
      · have huS := hS s hs u ((genArrow_iff_dihedralCoeff_ne_zero c.toGenGGRShape).mpr ⟨hus, hd⟩)
        exact Submodule.add_mem _ (Submodule.subset_span ⟨s, hs, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, huS, rfl⟩))

@[simp]
theorem genClosedSubrep_toSubmodule (cs : CoxeterSystem M W) (c : GenGGRCoeff M) (S : Set B)
    (hS : ∀ r ∈ S, ∀ t : B, genArrow c.toGenGGRShape r t → t ∈ S) :
    (genClosedSubrep cs c S hS).toSubmodule = Finsupp.supported ℂ ℂ S := by rfl

/-- Downward-closed vertex set `{s | ∃ i ∈ I, s ⪯ i}` associated to `I : Set B`. -/
def genDownSet (sh : GenGGRShape M) (I : Set B) : Set B :=
  {s | ∃ i ∈ I, genLE sh s i}

@[simp]
theorem mem_genDownSet_iff (sh : GenGGRShape M) (I : Set B) (s : B) :
    s ∈ genDownSet sh I ↔ ∃ i ∈ I, genLE sh s i := Iff.rfl

/-- Strict downward-closed vertex set `{s | (∃ i ∈ I, s ⪯ i) ∧ s ∉ I}` associated to `I : Set B`. -/
def genStrictDownSet (sh : GenGGRShape M) (I : Set B) : Set B :=
  {s | (∃ i ∈ I, genLE sh s i) ∧ s ∉ I}

@[simp]
theorem mem_genStrictDownSet_iff (sh : GenGGRShape M) (I : Set B) (s : B) :
    s ∈ genStrictDownSet sh I ↔ (∃ i ∈ I, genLE sh s i) ∧ s ∉ I := Iff.rfl

/-- Subrepresentation `⨁_{s ⪯ I} ℂ α_s` of `genGGRRep cs c` associated to `I : Set B`. -/
def genDownSubrep (cs : CoxeterSystem M W) (c : GenGGRCoeff M) (I : Set B) :
    Subrepresentation (genGGRRep cs c) :=
  genClosedSubrep cs c (genDownSet c.toGenGGRShape I) fun _ ⟨i, hi, hri⟩ _ hrt ↦
    ⟨i, hi, genLE_trans (genLE_of_genArrow hrt) hri⟩

@[simp]
theorem genDownSubrep_toSubmodule (cs : CoxeterSystem M W) (c : GenGGRCoeff M) (I : Set B) :
    (genDownSubrep cs c I).toSubmodule =
      Finsupp.supported ℂ ℂ (genDownSet c.toGenGGRShape I) := by rfl

theorem genDownSubrep_toSubmodule_eq_span (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) :
    (genDownSubrep cs c I).toSubmodule =
      Submodule.span ℂ
        ((fun s : B ↦ Finsupp.single s (1 : ℂ)) '' {s | ∃ i ∈ I, genLE c.toGenGGRShape s i}) := by
  rw [genDownSubrep_toSubmodule, Finsupp.supported_eq_span_single]; rfl

/-- Subrepresentation `⨁_{s ⪯ I, s ∉ I} ℂ α_s` of `genGGRRep cs c` associated to a
`genEquiv`-equivalence class `I`. -/
def genStrictDownSubrep (cs : CoxeterSystem M W) (c : GenGGRCoeff M) (I : Set B)
    (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    Subrepresentation (genGGRRep cs c) :=
  genClosedSubrep cs c (genStrictDownSet c.toGenGGRShape I) fun _ ⟨⟨i, hi, hri⟩, hrI⟩ _ hrt ↦ by
    refine ⟨⟨i, hi, genLE_trans (genLE_of_genArrow hrt) hri⟩, fun htI ↦ hrI ?_⟩
    obtain ⟨r₀, rfl⟩ := hI
    exact ⟨genLE_trans hri hi.1, genLE_trans htI.2 (genLE_of_genArrow hrt)⟩

@[simp]
theorem genStrictDownSubrep_toSubmodule (cs : CoxeterSystem M W) (c : GenGGRCoeff M) (I : Set B)
    (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    (genStrictDownSubrep cs c I hI).toSubmodule =
      Finsupp.supported ℂ ℂ (genStrictDownSet c.toGenGGRShape I) := by rfl

theorem genStrictDownSubrep_toSubmodule_eq_span (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    (genStrictDownSubrep cs c I hI).toSubmodule = Submodule.span ℂ
      ((fun s : B ↦ Finsupp.single s (1 : ℂ)) ''
        {s | (∃ i ∈ I, genLE c.toGenGGRShape s i) ∧ s ∉ I}) := by
  rw [genStrictDownSubrep_toSubmodule, Finsupp.supported_eq_span_single]; rfl

theorem genStrictDownSubrep_le (cs : CoxeterSystem M W) (c : GenGGRCoeff M) (I : Set B)
    (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    genStrictDownSubrep cs c I hI ≤ genDownSubrep cs c I := by
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, genStrictDownSubrep_toSubmodule,
    genDownSubrep_toSubmodule]
  exact Finsupp.supported_mono fun _ h ↦ h.1

/-- Equivalence-class subquotient representation of `genGGRRep cs c` on
`(⨁_{s ⪯ I} ℂ α_s) / (⨁_{s ⪯ I, s ∉ I} ℂ α_s)` associated to a `genEquiv`-class `I`. -/
noncomputable def genClassSubquotient (cs : CoxeterSystem M W) (c : GenGGRCoeff M) (I : Set B)
    (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    Representation ℂ W
      ((genDownSubrep cs c I).toSubmodule ⧸
        (Subrepresentation.ofLe (genStrictDownSubrep_le cs c I hI)).toSubmodule) :=
  Subrepresentation.subquotient (genStrictDownSubrep_le cs c I hI)

theorem genClassSubquotient_def (cs : CoxeterSystem M W) (c : GenGGRCoeff M) (I : Set B)
    (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    genClassSubquotient cs c I hI =
      Subrepresentation.subquotient (genStrictDownSubrep_le cs c I hI) := by rfl

private noncomputable def genClassCoordEquiv (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    ((genDownSubrep cs c I).toSubmodule ⧸
      (Subrepresentation.ofLe (genStrictDownSubrep_le cs c I hI)).toSubmodule) ≃ₗ[ℂ]
      (I →₀ ℂ) := by
  let p : (genDownSubrep cs c I).toSubmodule →ₗ[ℂ] (I →₀ ℂ) :=
    (Finsupp.lsubtypeDomain (M := ℂ) (R := ℂ) I).comp
      (genDownSubrep cs c I).toSubmodule.subtype
  have hsub : I ⊆ genDownSet c.toGenGGRShape I := fun s hs ↦ ⟨s, hs, genLE_refl _ s⟩
  have hp_surj : Function.Surjective p := fun u ↦ by
    let v : Finsupp.supported ℂ ℂ I := (Finsupp.supportedEquivFinsupp I).symm u
    refine ⟨⟨v.1, Finsupp.supported_mono hsub v.2⟩, ?_⟩
    have hcomp : (Finsupp.lsubtypeDomain (M := ℂ) (R := ℂ) I).comp
        ((Finsupp.supported ℂ ℂ I).subtype.comp
          (Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ) I).symm.toLinearMap) =
        LinearMap.id :=
      Finsupp.basisSingleOne.ext fun i ↦ by
        ext j
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.coe_basisSingleOne,
          Submodule.coe_subtype, Finsupp.supportedEquivFinsupp_symm_single,
          Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_apply, LinearMap.id_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
          rw [Finsupp.single_eq_of_ne (Ne.symm hij'), Finsupp.single_eq_of_ne (Ne.symm hij)]
    exact LinearMap.congr_fun hcomp u
  have hp_ker : LinearMap.ker p =
      (Subrepresentation.ofLe (genStrictDownSubrep_le cs c I hI)).toSubmodule := by
    ext ⟨v, hv⟩
    rw [LinearMap.mem_ker, Subrepresentation.mem_toSubmodule, Subrepresentation.mem_ofLe]
    change Finsupp.subtypeDomain (· ∈ I) v = 0 ↔ v ∈ Finsupp.supported ℂ ℂ _
    rw [Finsupp.ext_iff, Finsupp.mem_supported']
    have hv' := (Finsupp.mem_supported' _ _).mp hv
    refine ⟨fun h0 s hs ↦ ?_, fun hstrict ⟨s, hsI⟩ ↦ hstrict s fun h ↦ h.2 hsI⟩
    by_cases hsI' : s ∈ I
    · exact h0 ⟨s, hsI'⟩
    · exact hv' s fun h ↦ hs ⟨h, hsI'⟩
  exact (Submodule.quotEquivOfEq _ _ hp_ker.symm).trans (p.quotKerEquivOfSurjective hp_surj)

private lemma genClassCoordEquiv_mk (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀})
    (v : (genDownSubrep cs c I).toSubmodule) :
    genClassCoordEquiv cs c I hI (Submodule.Quotient.mk v) =
      Finsupp.lsubtypeDomain (M := ℂ) (R := ℂ) I v.1 := rfl

private lemma genClassCoordEquiv_symm_single (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) (i : I) :
    (genClassCoordEquiv cs c I hI).symm (Finsupp.single i 1) =
      Submodule.Quotient.mk ⟨Finsupp.single i.1 1,
        Finsupp.single_mem_supported ℂ 1 ⟨i.1, i.2, genLE_refl _ i.1⟩⟩ := by
  apply (genClassCoordEquiv cs c I hI).injective
  rw [LinearEquiv.apply_symm_apply, genClassCoordEquiv_mk]
  ext j; by_cases hij : i = j
  · subst hij; simp [Finsupp.lsubtypeDomain_apply]
  · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    simp only [Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_apply]
    rw [Finsupp.single_eq_of_ne (Ne.symm hij'), Finsupp.single_eq_of_ne (Ne.symm hij)]

private noncomputable def genClassModelRep (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    Representation ℂ W (I →₀ ℂ) where
  toFun w := (genClassCoordEquiv cs c I hI).conj (genClassSubquotient cs c I hI w)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [LinearEquiv.conj_apply_apply]

private noncomputable def genClassEquivModel (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    (genClassSubquotient cs c I hI).Equiv (genClassModelRep cs c I hI) :=
  Representation.Equiv.mk (genClassCoordEquiv cs c I hI) fun _ ↦
    LinearMap.ext fun _ ↦ by simp [genClassModelRep, LinearEquiv.conj_apply_apply]

private lemma genClassModelRep_simple_of_notMem (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀})
    {u : B} (hu : u ∉ I) :
    genClassModelRep cs c I hI (cs.simple u) = 1 := by
  refine Finsupp.basisSingleOne.ext fun x ↦ ?_
  rw [Finsupp.coe_basisSingleOne, one_apply_eq_self]
  change genClassCoordEquiv cs c I hI (genClassSubquotient cs c I hI (cs.simple u)
    ((genClassCoordEquiv cs c I hI).symm (Finsupp.single x 1))) = Finsupp.single x 1
  rw [genClassCoordEquiv_symm_single, genClassSubquotient_def,
    Subrepresentation.subquotient_apply_mk, genClassCoordEquiv_mk]
  have hux : u ≠ x.1 := fun h ↦ hu (h ▸ x.2)
  ext j
  change (genGGRRep cs c (cs.simple u) (Finsupp.single x.1 1)) j.1 = Finsupp.single x 1 j
  rw [genGGRRep_simple, genSimpleEnd_single_of_ne c hux, Finsupp.add_apply, Finsupp.smul_apply]
  have huj : u ≠ j.1 := fun h ↦ hu (h ▸ j.2)
  rw [Finsupp.single_eq_of_ne (Ne.symm huj), smul_zero, add_zero]
  by_cases hxj : x = j
  · subst hxj; simp
  · have hxj' : x.1 ≠ j.1 := fun h ↦ hxj (Subtype.ext h)
    rw [Finsupp.single_eq_of_ne (Ne.symm hxj'), Finsupp.single_eq_of_ne (Ne.symm hxj)]

private lemma genClassModelRep_simple_mem_single_self (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) (u : I) :
    genClassModelRep cs c I hI (cs.simple u.1) (Finsupp.single u 1) = -Finsupp.single u 1 := by
  change genClassCoordEquiv cs c I hI (genClassSubquotient cs c I hI (cs.simple u.1)
    ((genClassCoordEquiv cs c I hI).symm (Finsupp.single u 1))) = _
  rw [genClassCoordEquiv_symm_single, genClassSubquotient_def,
    Subrepresentation.subquotient_apply_mk, genClassCoordEquiv_mk]
  ext j
  change (genGGRRep cs c (cs.simple u.1) (Finsupp.single u.1 1)) j.1 =
    (-Finsupp.single u (1 : ℂ)) j
  rw [genGGRRep_simple, genSimpleEnd_single_self, Finsupp.neg_apply, Finsupp.neg_apply]
  by_cases huj : u = j
  · subst huj; simp
  · have huj' : u.1 ≠ j.1 := fun h ↦ huj (Subtype.ext h)
    rw [Finsupp.single_eq_of_ne (Ne.symm huj'), Finsupp.single_eq_of_ne (Ne.symm huj)]

private lemma genClassModelRep_simple_mem_single_of_ne (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) {u x : I} (hux : u ≠ x) :
    genClassModelRep cs c I hI (cs.simple u.1) (Finsupp.single x 1) =
      Finsupp.single x 1 +
        (((c.a u.1 x.1 : ℂ) / (c.a x.1 u.1 : ℂ)) *
          dihedralCoeff (c.δ (fun h ↦ hux (Subtype.ext h)))) • Finsupp.single u 1 := by
  change genClassCoordEquiv cs c I hI (genClassSubquotient cs c I hI (cs.simple u.1)
    ((genClassCoordEquiv cs c I hI).symm (Finsupp.single x 1))) = _
  rw [genClassCoordEquiv_symm_single, genClassSubquotient_def,
    Subrepresentation.subquotient_apply_mk, genClassCoordEquiv_mk]
  have hux' : u.1 ≠ x.1 := fun h ↦ hux (Subtype.ext h)
  ext j
  change (genGGRRep cs c (cs.simple u.1) (Finsupp.single x.1 1)) j.1 = _
  rw [genGGRRep_simple, genSimpleEnd_single_of_ne c hux', Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply]
  have eq1 : (Finsupp.single x.1 (1 : ℂ)) j.1 = (Finsupp.single x 1) j := by
    by_cases h : x = j
    · subst h; simp
    · have h' : x.1 ≠ j.1 := fun h₀ ↦ h (Subtype.ext h₀)
      rw [Finsupp.single_eq_of_ne (Ne.symm h'), Finsupp.single_eq_of_ne (Ne.symm h)]
  have eq2 : (Finsupp.single u.1 (1 : ℂ)) j.1 = (Finsupp.single u 1) j := by
    by_cases h : u = j
    · subst h; simp
    · have h' : u.1 ≠ j.1 := fun h₀ ↦ h (Subtype.ext h₀)
      rw [Finsupp.single_eq_of_ne (Ne.symm h'), Finsupp.single_eq_of_ne (Ne.symm h)]
  rw [eq1, eq2]

private lemma isReflectionAt_genClassModelRep_simple (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) (u : I) :
    IsReflectionAt (genClassModelRep cs c I hI (cs.simple u.1)) (Finsupp.single u 1) := by
  classical
  let f : Module.Dual ℂ (I →₀ ℂ) := Finsupp.linearCombination ℂ fun x : I ↦
    if hux : u = x then (2 : ℂ)
    else -(((c.a u.1 x.1 : ℂ) / (c.a x.1 u.1 : ℂ)) *
      dihedralCoeff (c.δ (fun h ↦ hux (Subtype.ext h))))
  have hf : f (Finsupp.single u 1) = 2 := by simp [f]
  have heq : genClassModelRep cs c I hI (cs.simple u.1) = (Module.reflection hf).toLinearMap := by
    refine Finsupp.basisSingleOne.ext fun x ↦ ?_
    rw [Finsupp.coe_basisSingleOne, LinearEquiv.coe_toLinearMap, Module.reflection_apply]
    by_cases hux : u = x
    · subst hux
      rw [genClassModelRep_simple_mem_single_self, hf, two_smul]
      abel
    · rw [genClassModelRep_simple_mem_single_of_ne cs c I hI hux]
      have hfx : f (Finsupp.single x 1) =
          -(((c.a u.1 x.1 : ℂ) / (c.a x.1 u.1 : ℂ)) *
            dihedralCoeff (c.δ (fun h ↦ hux (Subtype.ext h)))) := by simp [f, hux]
      rw [hfx, neg_smul, sub_neg_eq_add]
  rw [heq]; exact isReflectionAt_reflection hf

private lemma genClassModelRep_subrep_le_invariants (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀})
    {U : Subrepresentation (genClassModelRep cs c I hI)} (hU : U < ⊤) :
    U ≤ invariantsSubrepresentation (genClassModelRep cs c I hI) := by
  let ρI := genClassModelRep cs c I hI
  by_contra hnot
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, invariantsSubrepresentation_toSubmodule,
    IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨v, hvU, hvInv⟩ := hnot
  rw [Representation.mem_invariants_iff_of_closure_eq_top _ cs.subgroupClosure_range_simple]
    at hvInv
  push Not at hvInv; obtain ⟨_, ⟨s, rfl⟩, hs_ne⟩ := hvInv
  have hsI : s ∈ I := by_contra fun hsNot ↦ hs_ne <| by
    rw [genClassModelRep_simple_of_notMem cs c I hI hsNot, one_apply_eq_self]
  let s' : I := ⟨s, hsI⟩
  have hsU : Finsupp.single s' (1 : ℂ) ∈ U.toSubmodule :=
    (isReflectionAt_genClassModelRep_simple cs c I hI s').alpha_mem_of_not_fixed
      (U.apply_mem_toSubmodule (cs.simple s'.1)) hvU hs_ne
  have ⟨r₀, hIeq⟩ := hI
  have hmemI : ∀ u : B, u ∈ I ↔ genEquiv c.toGenGGRShape u r₀ := fun u ↦ by rw [hIeq]; rfl
  have hstep : ∀ {a b : B} (ha : a ∈ I) (hb : b ∈ I),
      genArrow c.toGenGGRShape a b →
      Finsupp.single (⟨a, ha⟩ : I) (1 : ℂ) ∈ U.toSubmodule →
      Finsupp.single (⟨b, hb⟩ : I) (1 : ℂ) ∈ U.toSubmodule := by
    intro a b ha hb hab haU
    obtain ⟨hba, hd⟩ := (genArrow_iff_dihedralCoeff_ne_zero c.toGenGGRShape).mp hab
    have hba' : (⟨b, hb⟩ : I) ≠ ⟨a, ha⟩ := fun h ↦ hba (congrArg Subtype.val h)
    have hact : ρI (cs.simple b) (Finsupp.single ⟨a, ha⟩ 1) ∈ U.toSubmodule :=
      U.apply_mem_toSubmodule (cs.simple b) haU
    rw [show b = (⟨b, hb⟩ : I).1 from rfl,
      genClassModelRep_simple_mem_single_of_ne cs c I hI hba'] at hact
    have hsub := U.toSubmodule.sub_mem hact haU
    rw [add_sub_cancel_left] at hsub
    have hsc : ((c.a b a : ℂ) / (c.a a b : ℂ)) * dihedralCoeff (c.δ hba) ≠ 0 :=
      mul_ne_zero (div_ne_zero (Units.ne_zero _) (Units.ne_zero _)) hd
    exact (U.toSubmodule.smul_mem_iff hsc).mp hsub
  have hpath : ∀ {u : B} (hp : Relation.ReflTransGen (genArrow c.toGenGGRShape) s u),
      ∀ t : I, Relation.ReflTransGen (genArrow c.toGenGGRShape) u t.1 →
      ∃ hu : u ∈ I, Finsupp.single (⟨u, hu⟩ : I) (1 : ℂ) ∈ U.toSubmodule := by
    intro u hp; induction hp with
    | refl => intro _ _; exact ⟨hsI, hsU⟩
    | @tail w y _ hwy ih =>
      intro t hyt
      obtain ⟨hwI, hwU⟩ := ih t (hyt.head hwy)
      have hyI : y ∈ I := (hmemI y).mpr
        ⟨genLE_trans (genLE_of_genArrow hwy) ((hmemI w).mp hwI).1,
          genLE_trans ((hmemI t.1).mp t.2).2 hyt⟩
      exact ⟨hyI, hstep hwI hyI hwy hwU⟩
  refine hU.ne (Subrepresentation.toSubmodule_injective ?_)
  rw [Subrepresentation.toSubmodule_top]; refine le_antisymm le_top ?_
  rw [← Finsupp.supported_univ, Finsupp.supported_eq_span_single ℂ (Set.univ : Set I)]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t, -, rfl⟩
  have hts : genLE c.toGenGGRShape t.1 s :=
    (genEquiv_trans ((hmemI t.1).mp t.2) (genEquiv_symm ((hmemI s).mp hsI))).1
  obtain ⟨_, htU⟩ := hpath hts t Relation.ReflTransGen.refl
  exact htU

/-- Every proper subrepresentation `U < ⊤` of `genClassSubquotient cs c I hI` has trivial
`W`-action. -/
theorem genClassSubquotient_subrep_le_invariants (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀})
    {U : Subrepresentation (genClassSubquotient cs c I hI)} (hU : U < ⊤) :
    U ≤ invariantsSubrepresentation (genClassSubquotient cs c I hI) := by
  let e := genClassEquivModel cs c I hI
  let iso := subrepOrderIsoOfEquiv e
  rw [← iso.le_iff_le, map_invariantsSubrepresentation_of_equiv e]
  exact genClassModelRep_subrep_le_invariants cs c I hI (iso.map_top ▸ (iso.lt_iff_lt).mpr hU)

/-- For any `genEquiv`-class `I`, `invariantsSubrepresentation (genClassSubquotient cs c I hI)` is
a coatom in the subrepresentation lattice. -/
theorem isCoatom_invariants_genClassSubquotient (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    IsCoatom (invariantsSubrepresentation (genClassSubquotient cs c I hI)) := by
  let e := genClassEquivModel cs c I hI
  let iso := subrepOrderIsoOfEquiv e
  have ⟨r₀, hr₀_eq⟩ := hI
  have hr₀I : r₀ ∈ I := by rw [hr₀_eq]; exact genEquiv_refl _ r₀
  let u₀ : I := ⟨r₀, hr₀I⟩
  have hnot_top : invariantsSubrepresentation (genClassSubquotient cs c I hI) ≠ ⊤ := by
    intro htop
    have htop' : invariantsSubrepresentation (genClassModelRep cs c I hI) = ⊤ := by
      rw [← map_invariantsSubrepresentation_of_equiv e, htop, iso.map_top]
    have hfix := (mem_invariantsSubrepresentation (genClassModelRep cs c I hI)
      (Finsupp.single u₀ 1)).mp
      (by change Finsupp.single u₀ 1 ∈ (invariantsSubrepresentation _).toSubmodule
          rw [htop', Subrepresentation.toSubmodule_top]; exact Submodule.mem_top)
      (cs.simple u₀.1)
    rw [genClassModelRep_simple_mem_single_self] at hfix
    have h1 := congrArg (fun f : I →₀ ℂ ↦ f u₀) hfix
    simp at h1; norm_num at h1
  exact ⟨hnot_top, fun U hlt ↦ by_contra fun hUtop ↦
    hlt.not_ge (genClassSubquotient_subrep_le_invariants cs c I hI
      (lt_top_iff_ne_top.mpr hUtop))⟩

/-- For any `genEquiv`-class `I`, the quotient of `V_I = genClassSubquotient cs c I hI` by its
`W`-invariant subrepresentation is irreducible. -/
theorem isIrreducible_quotient_invariants_genClassSubquotient (cs : CoxeterSystem M W)
    (c : GenGGRCoeff M) (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    (invariantsSubrepresentation (genClassSubquotient cs c I hI)).quotient.IsIrreducible :=
  (Subrepresentation.isIrreducible_quotient_iff_isCoatom _).mpr
    (isCoatom_invariants_genClassSubquotient cs c I hI)

private lemma nontrivial_genClassSubquotient (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    Nontrivial ((genDownSubrep cs c I).toSubmodule ⧸
      (Subrepresentation.ofLe (genStrictDownSubrep_le cs c I hI)).toSubmodule) := by
  obtain ⟨r₀, hr₀_eq⟩ := hI
  have hne : Nonempty I := ⟨⟨r₀, by rw [hr₀_eq]; exact genEquiv_refl _ r₀⟩⟩
  have hnt : Nontrivial (I →₀ ℂ) := by
    obtain ⟨u⟩ := hne
    exact ⟨⟨Finsupp.single u 1, 0, Finsupp.single_ne_zero.mpr one_ne_zero⟩⟩
  exact (genClassCoordEquiv cs c I ⟨r₀, hr₀_eq⟩).symm.injective.nontrivial

/-- Structure of the equivalence-class subquotient `V_I = genClassSubquotient cs c I hI`: either
`V_I` is irreducible, or `invariantsSubrepresentation V_I` is its unique maximal proper
subrepresentation (`⊥ < V₀ < ⊤`, `∀ U < ⊤, U ≤ V₀`) and `V_I / V₀` is irreducible. -/
theorem isIrreducible_or_invariants_maximal_genClassSubquotient (cs : CoxeterSystem M W)
    (c : GenGGRCoeff M) (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    (genClassSubquotient cs c I hI).IsIrreducible ∨
      (⊥ < invariantsSubrepresentation (genClassSubquotient cs c I hI) ∧
        invariantsSubrepresentation (genClassSubquotient cs c I hI) < ⊤ ∧
        (∀ U : Subrepresentation (genClassSubquotient cs c I hI),
          U < ⊤ → U ≤ invariantsSubrepresentation (genClassSubquotient cs c I hI)) ∧
        (invariantsSubrepresentation (genClassSubquotient cs c I hI)).quotient.IsIrreducible) := by
  by_cases hirr : (genClassSubquotient cs c I hI).IsIrreducible
  · exact Or.inl hirr
  · refine Or.inr ?_
    have hcoatom := isCoatom_invariants_genClassSubquotient cs c I hI
    have hnt := nontrivial_genClassSubquotient cs c I hI
    have hbot_lt : ⊥ < invariantsSubrepresentation (genClassSubquotient cs c I hI) :=
      (eq_bot_or_bot_lt _).resolve_left fun hbot ↦ hirr ⟨fun U ↦ (eq_or_ne U ⊤).symm.imp
        (fun hU ↦ le_bot_iff.mp (hbot ▸ genClassSubquotient_subrep_le_invariants cs c I hI
          (lt_top_iff_ne_top.mpr hU))) id⟩
    exact ⟨hbot_lt, lt_top_iff_ne_top.mpr hcoatom.1,
      fun U hU ↦ genClassSubquotient_subrep_le_invariants cs c I hI hU,
      isIrreducible_quotient_invariants_genClassSubquotient cs c I hI⟩

/-- For any `genEquiv`-equivalence class `I`, `genClassSubquotient cs c I hI` is indecomposable. -/
theorem isIndecomposableRep_genClassSubquotient (cs : CoxeterSystem M W) (c : GenGGRCoeff M)
    (I : Set B) (hI : ∃ r₀ : B, I = {s | genEquiv c.toGenGGRShape s r₀}) :
    IsIndecomposableRep (genClassSubquotient cs c I hI) := by
  have hnt := nontrivial_genClassSubquotient cs c I hI
  rw [isIndecomposableRep_iff]; refine ⟨hnt, fun U₁ U₂ hU ↦ ?_⟩
  by_contra hne; push Not at hne
  have h1 := genClassSubquotient_subrep_le_invariants cs c I hI
    (lt_top_iff_ne_top.mpr fun h ↦ hne.2 (eq_bot_of_top_isCompl (h ▸ hU)))
  have h2 := genClassSubquotient_subrep_le_invariants cs c I hI
    (lt_top_iff_ne_top.mpr fun h ↦ hne.1 (eq_bot_of_top_isCompl (h ▸ hU.symm)))
  exact (isCoatom_invariants_genClassSubquotient cs c I hI).1
    (top_unique (hU.codisjoint.top_le.trans (sup_le h1 h2)))

end DirectedPreorder

/-! ### Four-Vertex Square Example with Two Directed Infinite Edges -/

section FourVertexExample

/-- Four-vertex Coxeter matrix on `Fin 4` (`0 = s, 1 = t, 2 = r, 3 = u`) with `M 0 1 = M 3 2 = 3`,
`M 1 3 = M 0 2 = 0` (`∞`), and non-adjacent entries `M 0 3 = M 1 2 = 2`. -/
@[expose]
def example55CoxeterMatrix : CoxeterMatrix (Fin 4) where
  M := !![1, 3, 0, 2; 3, 1, 2, 0; 0, 2, 1, 3; 2, 0, 3, 1]
  isSymm := by decide
  diagonal i := by fin_cases i <;> decide
  off_diagonal i j hij := by fin_cases i <;> fin_cases j <;> simp_all

@[simp] theorem example55CoxeterMatrix_zero_one : example55CoxeterMatrix 0 1 = 3 := rfl
@[simp] theorem example55CoxeterMatrix_three_two : example55CoxeterMatrix 3 2 = 3 := rfl
@[simp] theorem example55CoxeterMatrix_one_three : example55CoxeterMatrix 1 3 = 0 := rfl
@[simp] theorem example55CoxeterMatrix_zero_two : example55CoxeterMatrix 0 2 = 0 := rfl
@[simp] theorem example55CoxeterMatrix_zero_three : example55CoxeterMatrix 0 3 = 2 := rfl
@[simp] theorem example55CoxeterMatrix_one_two : example55CoxeterMatrix 1 2 = 2 := rfl

private lemma example55_symm_eq {i j : Fin 4} :
    example55CoxeterMatrix j i = example55CoxeterMatrix i j :=
  example55CoxeterMatrix.symmetric j i

private def example55δAux : ∀ i j : Fin 4, i ≠ j → GenDihedralParam (example55CoxeterMatrix i j)
  | 0, 1, _ => .fin (by decide) 1 (by decide) (by decide)
  | 1, 0, _ => .fin (by decide) 1 (by decide) (by decide)
  | 2, 3, _ => .fin (by decide) 1 (by decide) (by decide)
  | 3, 2, _ => .fin (by decide) 1 (by decide) (by decide)
  | 0, 3, _ => .fin (by decide) 1 (by decide) (by decide)
  | 3, 0, _ => .fin (by decide) 1 (by decide) (by decide)
  | 1, 2, _ => .fin (by decide) 1 (by decide) (by decide)
  | 2, 1, _ => .fin (by decide) 1 (by decide) (by decide)
  | 1, 3, _ => .infTR rfl
  | 3, 1, _ => .infRT rfl
  | 0, 2, _ => .infTR rfl
  | 2, 0, _ => .infRT rfl
  | 0, 0, h => False.elim (h rfl)
  | 1, 1, h => False.elim (h rfl)
  | 2, 2, h => False.elim (h rfl)
  | 3, 3, h => False.elim (h rfl)

private lemma example55δAux_symm : ∀ (i j : Fin 4) (hij : i ≠ j),
    example55δAux j i hij.symm =
      (example55δAux i j hij).swap.cast example55_symm_eq.symm
  | 0, 1, _ | 1, 0, _ | 2, 3, _ | 3, 2, _
  | 0, 3, _ | 3, 0, _ | 1, 2, _ | 2, 1, _
  | 1, 3, _ | 3, 1, _ | 0, 2, _ | 2, 0, _ => rfl
  | 0, 0, h | 1, 1, h | 2, 2, h | 3, 3, h => False.elim (h rfl)

/-- Explicit `GenGGRCoeff` witness for `example55CoxeterMatrix` satisfying `δ_{tu} = ϱ_u^t` and
`δ_{sr} = ϱ_r^s`. -/
noncomputable def example55GenCoeff : GenGGRCoeff example55CoxeterMatrix where
  δ {i j} hij := example55δAux i j hij
  δ_symm {i j} hij := example55δAux_symm i j hij
  a _ _ := 1
  a_diag _ := rfl

@[simp]
theorem example55GenCoeff_δ_one_three :
    example55GenCoeff.δ (by decide : (1 : Fin 4) ≠ 3) = .infTR rfl := by rfl

@[simp]
theorem example55GenCoeff_δ_zero_two :
    example55GenCoeff.δ (by decide : (0 : Fin 4) ≠ 2) = .infTR rfl := by rfl

private lemma dihedralCoeff_eq_zero_of_param_two (p : GenDihedralParam 2) :
    dihedralCoeff p = 0 := by
  cases p with
  | infRT hm | infTR hm | infZ hm _ => exact absurd hm (by decide)
  | fin _ k hk hkm =>
    obtain rfl : k = 1 := by omega
    rw [dihedralCoeff_fin]
    have hcos : Real.cos (((1 : ℕ) : ℝ) * Real.pi / ((2 : ℕ) : ℝ)) = 0 := by
      simp [Real.cos_pi_div_two]
    rw [hcos, Complex.ofReal_zero, mul_zero]

/-- For any `c : GenGGRCoeff example55CoxeterMatrix` with `δ_{tu} = .infTR rfl` and
`δ_{sr} = .infTR rfl`, the two-dimensional subspace `ℂ⟨α_u, α_r⟩` (`u = 3`, `r = 2`) is a
`W`-subrepresentation of `genGGRRep cs c`. -/
noncomputable def example55Subrep {W : Type*} [Group W]
    (cs : CoxeterSystem example55CoxeterMatrix W)
    (c : GenGGRCoeff example55CoxeterMatrix)
    (htu : c.δ (by decide : (1 : Fin 4) ≠ 3) = .infTR rfl)
    (hsr : c.δ (by decide : (0 : Fin 4) ≠ 2) = .infTR rfl) :
    Subrepresentation (genGGRRep cs c) where
  toSubmodule := Submodule.span ℂ {Finsupp.single (3 : Fin 4) (1 : ℂ), Finsupp.single 2 1}
  apply_mem_toSubmodule := by
    have hclosed : ∀ x ∈ ({3, 2} : Set (Fin 4)), ∀ y : Fin 4,
        genArrow c.toGenGGRShape x y → y ∈ ({3, 2} : Set (Fin 4)) := by
      intro x hx y hxy
      obtain ⟨hyx, hd⟩ := (genArrow_iff_dihedralCoeff_ne_zero c.toGenGGRShape).mp hxy
      rcases hx with rfl | rfl
      · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y, rfl⟩
        · exact absurd (dihedralCoeff_eq_zero_of_param_two (c.δ hyx)) hd
        · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y, rfl⟩
          · have h13 : (1 : Fin 4) ≠ 3 := by decide
            have hc' := (congrArg dihedralCoeff ((congrArg c.δ (Subsingleton.elim hyx h13)).trans
              htu)).trans (dihedralCoeff_infTR rfl)
            exact absurd hc' hd
          · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y, rfl⟩
            · exact Or.inr rfl
            · obtain rfl : y = 0 := Subsingleton.elim y 0
              exact absurd rfl hyx
      · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y, rfl⟩
        · have h02 : (0 : Fin 4) ≠ 2 := by decide
          have hc' := (congrArg dihedralCoeff ((congrArg c.δ (Subsingleton.elim hyx h02)).trans
            hsr)).trans (dihedralCoeff_infTR rfl)
          exact absurd hc' hd
        · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y, rfl⟩
          · exact absurd (dihedralCoeff_eq_zero_of_param_two (c.δ hyx)) hd
          · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y, rfl⟩
            · exact absurd rfl hyx
            · obtain rfl : y = 0 := Subsingleton.elim y 0
              exact Or.inl rfl
    have hspan : Submodule.span ℂ {Finsupp.single (3 : Fin 4) (1 : ℂ), Finsupp.single 2 1} =
        (genClosedSubrep cs c ({3, 2} : Set (Fin 4)) hclosed).toSubmodule := by
      rw [genClosedSubrep_toSubmodule, Finsupp.supported_eq_span_single]
      congr 1; ext v; simp [or_comm]
    intro w v hv; rw [hspan] at hv ⊢
    exact (genClosedSubrep cs c ({3, 2} : Set (Fin 4)) hclosed).apply_mem_toSubmodule w hv

@[simp]
theorem example55Subrep_toSubmodule {W : Type*} [Group W]
    (cs : CoxeterSystem example55CoxeterMatrix W)
    (c : GenGGRCoeff example55CoxeterMatrix)
    (htu : c.δ (by decide : (1 : Fin 4) ≠ 3) = .infTR rfl)
    (hsr : c.δ (by decide : (0 : Fin 4) ≠ 2) = .infTR rfl) :
    (example55Subrep cs c htu hsr).toSubmodule =
      Submodule.span ℂ {Finsupp.single (3 : Fin 4) (1 : ℂ), Finsupp.single 2 1} := by rfl

end FourVertexExample

end Papers.arxiv_2306_12846
