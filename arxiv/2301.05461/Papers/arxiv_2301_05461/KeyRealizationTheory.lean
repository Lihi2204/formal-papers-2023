module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Endre Boros, Kazuhisa
   Makino, "Hypergraph Horn functions", arXiv:2301.05461, https://arxiv.org/abs/2301.05461.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05461.Defs
public import Papers.arxiv_2301_05461.RealizersAndGenerators
public import Papers.arxiv_2301_05461.Characterizations

/-!
# Hypergraph Horn Functions: Key Realization Theory

Formalization of the key realization characterizations (`\label{lemma-xop1}`,
`\label{lemma-xop2}`, `\label{l-key-Horn-iff}`) from Section 5.3 of *Hypergraph Horn Functions*
(`hypergraph_horn.tex`), including complete disproofs and repairs
for Errata 2 and 3 as well as a nontrivial `Fin 3` witness satisfying all standing hypotheses.

## Main declarations

- **Errata 2 & 3 disproofs**:
  `not_lemma_xop1_without_nonempty_fin_two`,
  `not_lemma_xop2_without_nonempty_fin_two`,
  `not_l_key_Horn_iff_definite_horn_fin_three`.
- **Repaired key realizability (`\label{lemma-xop1}`, `\label{lemma-xop2}`,
  `\label{l-key-Horn-iff}`)**:
  `minKeys_eq_iff_of_isAntichain_of_isDefiniteHorn`,
  `minKeys_eq_iff_of_isAntichain_of_isHypergraphHorn`,
  `circularCNF_potentialImplicateSets_le_of_isHypergraphHorn_minKeys_eq`,
  `exists_isHypergraphHorn_minKeys_eq_iff`,
  `existsUnique_max_minorant_isHypergraphHorn_minKeys_eq`.
- **Non-vacuity witness**:
  `exists_nontrivial_minKeys_eq_witness_fin_three`.
-/

@[expose] public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Finset

/-! ### 1. Errata 2 & 3 Disproofs -/

section ErrataAndRealizability

private lemma univ_mem_minKeys_const_true :
    (Finset.univ : Finset (Fin 2)) ∈ minKeys (fun _ : Finset (Fin 2) ↦ true) := by
  let h : Finset (Fin 2) → Bool := fun _ ↦ true
  have hh : IsDefiniteHorn h :=
    ⟨∅, fun c hc ↦ absurd hc (Finset.notMem_empty _), evalHornCNF_empty.symm⟩
  refine mem_minKeys_iff.mpr ⟨isKey_iff.mpr (Finset.Subset.antisymm (Finset.subset_univ _)
    (subset_hornClosure h Finset.univ)), fun K' hssub hK' ↦ hssub.ne ?_⟩
  exact (isKey_iff_forall_mem_trueFinset hh).mp hK' K' (mem_trueFinset_iff.mpr rfl) Subset.rfl

/-- **Erratum 2 disproof (`\label{lemma-xop1}`)**: without `K.Nonempty`, original `lemma-xop1`
fails on `Fin 2` with `K = ∅` and `h = fun _ ↦ true`. -/
theorem not_lemma_xop1_without_nonempty_fin_two :
    ∃ (K : Finset (Finset (Fin 2))) (h : Finset (Fin 2) → Bool),
      IsAntichain (· ⊆ ·) (K : Set (Finset (Fin 2))) ∧ IsDefiniteHorn h ∧
      K.transversalDual.complFamily ⊆ trueFinset h ∧
      (∀ F ∈ hypergraphUpperClosure K \ {Finset.univ}, h F = false) ∧ minKeys h ≠ K := by
  refine ⟨∅, fun _ ↦ true, by simp,
    ⟨∅, fun c hc ↦ absurd hc (Finset.notMem_empty _), evalHornCNF_empty.symm⟩,
    fun T _ ↦ mem_trueFinset_iff.mpr rfl, fun F hF ↦ ?_, fun hEq ↦ ?_⟩
  · rw [Finset.mem_sdiff, mem_hypergraphUpperClosure_iff] at hF
    exact absurd hF.1.choose_spec.1 (Finset.notMem_empty _)
  · exact Finset.notMem_empty _ (hEq ▸ univ_mem_minKeys_const_true)

/-- **Erratum 2 disproof (`\label{lemma-xop2}`)**: without `K.Nonempty`, original `lemma-xop2`
fails on `Fin 2` with `K = ∅` and `h = fun _ ↦ true`. -/
theorem not_lemma_xop2_without_nonempty_fin_two :
    ∃ (K : Finset (Finset (Fin 2))) (h : Finset (Fin 2) → Bool),
      IsAntichain (· ⊆ ·) (K : Set (Finset (Fin 2))) ∧ IsHypergraphHorn h ∧
      implicateSets h ⊆ potentialImplicateSets K ∧
      (∀ F ∈ hypergraphUpperClosure K \ {Finset.univ},
        ∃ I ∈ implicateSets h, (I \ F).card = 1) ∧
      minKeys h ≠ K := by
  have hcirc_empty : circularCNF (∅ : Finset (Finset (Fin 2))) = ∅ := by
    ext c; simp only [mem_circularCNF_iff, Finset.notMem_empty, false_and, exists_false]
  refine ⟨∅, fun _ ↦ true, by simp,
    ⟨∅, by rw [hcirc_empty, evalHornCNF_empty]⟩,
    fun I _ ↦ ?_, fun F hF ↦ ?_, fun hEq ↦ ?_⟩
  · rw [mem_potentialImplicateSets_iff, isPotentialImplicateSet_iff]
    intro S hS
    rw [Finset.transversalDual_empty, Finset.complFamily_singleton, Finset.mem_singleton] at hS
    subst hS; rw [evalHornCNF_circularCNF_eq_true_iff]
    intro E hE; rw [Finset.mem_singleton] at hE
    rw [hE, Finset.compl_empty, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _),
      Finset.card_empty]
    decide
  · rw [Finset.mem_sdiff, mem_hypergraphUpperClosure_iff] at hF
    exact absurd hF.1.choose_spec.1 (Finset.notMem_empty _)
  · exact Finset.notMem_empty _ (hEq ▸ univ_mem_minKeys_const_true)

private lemma singleton_lt_two_mem_erratumThree_complFamily {a : Fin 3} (ha : a ≠ 2) :
    ({a} : Finset (Fin 3)) ∈
      ({{0, 1}, {2}} : Finset (Finset (Fin 3))).transversalDual.complFamily := by
  rw [Finset.mem_complFamily_iff, Finset.mem_transversalDual_iff, Finset.isMinimalTransversal_iff]
  refine ⟨fun E hE ↦ ?_, fun T' hssub hT' ↦ ?_⟩
  · rcases Finset.mem_insert.mp hE with rfl | hE2
    · fin_cases a <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩; exact (ha rfl).elim]
    · rw [Finset.mem_singleton] at hE2; subst hE2; exact ⟨2, by simp [ha.symm]⟩
  · have h2 : (2 : Fin 3) ∈ T' := by
      obtain ⟨x, hx⟩ := hT' {2} (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [Finset.mem_inter, Finset.mem_singleton] at hx; exact hx.2 ▸ hx.1
    obtain ⟨y, hy⟩ := hT' {0, 1} (Finset.mem_insert_self _ _)
    rw [Finset.mem_inter] at hy
    have hyc : y ∈ ({a} : Finset (Fin 3))ᶜ := hssub.subset hy.1
    exact hssub.ne (Finset.Subset.antisymm hssub.subset fun x hx ↦ by
      fin_cases a <;> fin_cases x <;> fin_cases y <;> simp_all)

private lemma no_implicate_diff_singleton_two {I : Finset (Fin 3)}
    (h0 : (I \ {0}).card ≠ 1) (h1 : (I \ {1}).card ≠ 1) : (I \ {2}).card ≠ 1 := by
  have hdec : ∀ J : Finset (Fin 3),
      (J \ {0}).card ≠ 1 → (J \ {1}).card ≠ 1 → (J \ {2}).card ≠ 1 := by decide
  exact hdec I h0 h1

private lemma not_exists_isHypergraphHorn_erratumThree :
    ¬ ∃ g : Finset (Fin 3) → Bool,
      IsHypergraphHorn g ∧ minKeys g = ({{0, 1}, {2}} : Finset (Finset (Fin 3))) := by
  let K : Finset (Finset (Fin 3)) := {{0, 1}, {2}}
  rintro ⟨g, hg, hgK⟩
  have hg_dh : IsDefiniteHorn g := hg.isDefiniteHorn
  have hmax_eq : maxNontrivialTrueSets g = K.transversalDual.complFamily := by
    rw [maxNontrivialTrueSets_eq_transversalDual_compl hg_dh, hgK]
  have htrue_lt2 : ∀ a : Fin 3, a ≠ 2 → ({a} : Finset (Fin 3)) ∈ trueFinset g := fun a ha ↦
    mem_trueFinset_iff.mpr (mem_maxNontrivialTrueSets_iff.mp
      (hmax_eq ▸ singleton_lt_two_mem_erratumThree_complFamily ha)).2.1
  have h2_key : IsKey g {2} :=
    (mem_minKeys_iff.mp (hgK ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  have h2_false : g {2} = false := by
    by_contra h2t
    have h2_mem : ({2} : Finset (Fin 3)) ∈ trueFinset g := by
      rw [mem_trueFinset_iff]; cases hv : g {2} <;> simp_all
    have hEq := (isKey_iff_forall_mem_trueFinset hg_dh).mp h2_key {2} h2_mem Subset.rfl
    have h02 : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := hEq ▸ Finset.mem_univ 0
    simp at h02
  obtain ⟨I, hI, hIcard⟩ := isHypergraphHorn_iff_forall_false.mp hg {2} h2_false
  exact no_implicate_diff_singleton_two
    (card_sdiff_ne_one_of_mem_implicateSets hI (htrue_lt2 0 (by decide)))
    (card_sdiff_ne_one_of_mem_implicateSets hI (htrue_lt2 1 (by decide))) hIcard

/-- **Erratum 3 disproof (`\label{l-key-Horn-iff}`)**: on `Fin 3`, `K = {{0, 1}, {2}}` is
nonempty, Sperner, and realized by a definite Horn function, yet admits no hypergraph Horn
realizer and `{2} ∉ minKeys (evalHornCNF (circularCNF (potentialImplicateSets K)))`. -/
theorem not_l_key_Horn_iff_definite_horn_fin_three :
    ∃ (K : Finset (Finset (Fin 3))) (h : Finset (Fin 3) → Bool),
      K.Nonempty ∧ IsAntichain (· ⊆ ·) (K : Set (Finset (Fin 3))) ∧ IsDefiniteHorn h ∧
      minKeys h = K ∧
      ({2} : Finset (Fin 3)) ∉ minKeys (evalHornCNF (circularCNF (potentialImplicateSets K))) ∧
      minKeys (evalHornCNF (circularCNF (potentialImplicateSets K))) ≠ K ∧
      ¬ ∃ g : Finset (Fin 3) → Bool, IsHypergraphHorn g ∧ minKeys g = K := by
  let K : Finset (Finset (Fin 3)) := {{0, 1}, {2}}
  let Φ : Finset (Finset (Fin 3) × Fin 3) := {({2}, 0), ({2}, 1), ({0, 1}, 2)}
  let h : Finset (Fin 3) → Bool := evalHornCNF Φ
  have hh : IsDefiniteHorn h := ⟨Φ, isDefiniteHornCNF_iff.mpr (by decide), rfl⟩
  have htrue : ∀ T : Finset (Fin 3),
      T ∈ trueFinset h ↔ ((2 : Fin 3) ∈ T ↔ (0 : Fin 3) ∈ T ∧ (1 : Fin 3) ∈ T) := fun T ↦ by
    rw [mem_trueFinset_iff]; change evalHornCNF Φ T = true ↔ _; rw [evalHornCNF_eq_true_iff]
    simp only [Φ, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      Finset.singleton_subset_iff, Finset.insert_subset_iff]; tauto
  have hkey_dec : ∀ X : Finset (Fin 3),
      (∀ T : Finset (Fin 3), ((2 : Fin 3) ∈ T ↔ (0 : Fin 3) ∈ T ∧ (1 : Fin 3) ∈ T) →
        X ⊆ T → T = Finset.univ) ↔
        ({0, 1} : Finset (Fin 3)) ⊆ X ∨ ({2} : Finset (Fin 3)) ⊆ X := by
    decide
  have hkey : ∀ X : Finset (Fin 3),
      IsKey h X ↔ ({0, 1} : Finset (Fin 3)) ⊆ X ∨ ({2} : Finset (Fin 3)) ⊆ X := fun X ↦ by
    rw [isKey_iff_forall_mem_trueFinset hh]; simpa only [htrue] using hkey_dec X
  have hmin_dec : ∀ X : Finset (Fin 3),
      ((({0, 1} : Finset (Fin 3)) ⊆ X ∨ ({2} : Finset (Fin 3)) ⊆ X) ∧
        ∀ X' ⊂ X, ¬ (({0, 1} : Finset (Fin 3)) ⊆ X' ∨ ({2} : Finset (Fin 3)) ⊆ X')) ↔
      X ∈ ({{0, 1}, {2}} : Finset (Finset (Fin 3))) := by decide
  have hmin : minKeys h = K := by
    ext X; rw [mem_minKeys_iff]; simpa only [hkey] using hmin_dec X
  have hKanti : IsAntichain (· ⊆ ·) (K : Set (Finset (Fin 3))) := by
    intro A hA B hB hne hsub
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
      first | exact hne rfl | exact absurd hsub (by decide)
  have h2_not_min :
      ({2} : Finset (Fin 3)) ∉ minKeys (evalHornCNF (circularCNF (potentialImplicateSets K))) := by
    let g := evalHornCNF (circularCNF (potentialImplicateSets K))
    intro hmem
    have hg_true : g {2} = true := by
      rw [show g {2} = evalHornCNF (circularCNF (potentialImplicateSets K)) {2} from rfl,
        evalHornCNF_circularCNF_eq_true_iff]
      intro I hI; rw [mem_potentialImplicateSets_iff, isPotentialImplicateSet_iff] at hI
      have h0 := hI {0} (singleton_lt_two_mem_erratumThree_complFamily (by decide))
      have h1 := hI {1} (singleton_lt_two_mem_erratumThree_complFamily (by decide))
      rw [evalHornCNF_circularCNF_eq_true_iff] at h0 h1
      exact no_implicate_diff_singleton_two
        (h0 I (Finset.mem_singleton_self I)) (h1 I (Finset.mem_singleton_self I))
    have hEq := (isKey_iff_forall_mem_trueFinset (isDefiniteHorn_evalHornCNF_circularCNF _)).mp
      (mem_minKeys_iff.mp hmem).1 {2} (mem_trueFinset_iff.mpr hg_true) Subset.rfl
    have h02 : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := hEq ▸ Finset.mem_univ 0
    simp at h02
  refine ⟨K, h, ⟨{2}, by simp [K]⟩, hKanti, hh, hmin, h2_not_min,
    fun hEq ↦ h2_not_min (by rw [hEq]; simp [K]), not_exists_isHypergraphHorn_erratumThree⟩

/-! ### 2. Repaired Key Realizability -/

section RepairedRealizability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Repaired `\label{lemma-xop1}`**: a nonempty Sperner hypergraph `K` is the minimal key set
of a definite Horn function `h` if and only if `K.transversalDual.complFamily ⊆ trueFinset h` and
every proper subset in `hypergraphUpperClosure K` is a false set of `h`. -/
theorem minKeys_eq_iff_of_isAntichain_of_isDefiniteHorn {K : Finset (Finset V)}
    {h : Finset V → Bool} (hKne : K.Nonempty)
    (hKanti : IsAntichain (· ⊆ ·) (K : Set (Finset V))) (hh : IsDefiniteHorn h) :
    minKeys h = K ↔
      K.transversalDual.complFamily ⊆ trueFinset h ∧
        ∀ F ∈ hypergraphUpperClosure K \ {Finset.univ}, h F = false := by
  have hreal := keyRealizers_eq_modelRealizers_of_isAntichain hKanti
  constructor
  · intro hmin
    have hmax : maxNontrivialTrueSets h = K.transversalDual.complFamily :=
      (mem_modelRealizers_iff.mp (hreal ▸ mem_keyRealizers_iff.mpr ⟨hh, hmin⟩)).2
    refine ⟨fun T hT ↦ ?_, fun F hF ↦ ?_⟩
    · rw [← hmax, mem_maxNontrivialTrueSets_iff] at hT; exact mem_trueFinset_iff.mpr hT.2.1
    · rw [Finset.mem_sdiff, Finset.mem_singleton, mem_hypergraphUpperClosure_iff] at hF
      obtain ⟨⟨J, hJK, hJF⟩, hFne⟩ := hF
      have hJkey : IsKey h J := (mem_minKeys_iff.mp (hmin ▸ hJK)).1
      cases hFh : h F
      · rfl
      · exact absurd ((isKey_iff_forall_mem_trueFinset hh).mp hJkey F
          (mem_trueFinset_iff.mpr hFh) hJF) hFne
  · rintro ⟨hMsub, hFfalse⟩
    have hmax_eq : maxNontrivialTrueSets h = K.transversalDual.complFamily := by
      have hsub1 : K.transversalDual.complFamily ⊆ maxNontrivialTrueSets h := fun M hM ↦ by
        have hM_indep : K.IsMaxIndepFamily M :=
          Finset.mem_maxIndepFamily_iff.mp
            (Finset.transversalDual_complFamily_eq_maxIndepFamily K ▸ hM)
        have hMne : M ≠ Finset.univ := by
          intro rfl; obtain ⟨J, hJK⟩ := hKne
          have hMc : (Finset.univ : Finset V)ᶜ ∈ K.transversalDual := by
            simpa [Finset.mem_complFamily_iff] using hM
          obtain ⟨x, hx⟩ := (Finset.mem_transversalDual_iff.mp hMc).1 J hJK; simp at hx
        refine mem_maxNontrivialTrueSets_iff.mpr ⟨hMne, mem_trueFinset_iff.mp (hMsub hM), ?_⟩
        intro T' hssub hT'ne
        have hnot : ¬ K.IsIndepFamily T' := hM_indep.2 T' hssub
        rw [Finset.isIndepFamily_iff] at hnot; push Not at hnot
        obtain ⟨J, hJK, hJT'⟩ := hnot
        exact hFfalse T' (Finset.mem_sdiff.mpr
          ⟨mem_hypergraphUpperClosure_iff.mpr ⟨J, hJK, hJT'⟩,
            Finset.notMem_singleton.mpr hT'ne⟩)
      refine Finset.Subset.antisymm (fun T hT ↦ ?_) hsub1
      obtain ⟨hTne, hTtrue, -⟩ := mem_maxNontrivialTrueSets_iff.mp hT
      have hTind : K.IsIndepFamily T := Finset.isIndepFamily_iff.mpr fun J hJK hJT ↦ by
        have hTf := hFfalse T (Finset.mem_sdiff.mpr
          ⟨mem_hypergraphUpperClosure_iff.mpr ⟨J, hJK, hJT⟩, Finset.notMem_singleton.mpr hTne⟩)
        rw [hTtrue] at hTf; cases hTf
      have hTctr : K.IsTransversal Tᶜ :=
        Finset.isTransversal_iff_isIndepFamily_compl.mpr (by simpa using hTind)
      obtain ⟨S, hSTc, hSmin⟩ := Finset.exists_isMinimalTransversal_subset_of_isTransversal hTctr
      have hSc_mem : Sᶜ ∈ K.transversalDual.complFamily := by
        rw [Finset.mem_complFamily_iff, compl_compl, Finset.mem_transversalDual_iff]; exact hSmin
      have hEq : T = Sᶜ := (isAntichain_maxNontrivialTrueSets h).eq hT (hsub1 hSc_mem)
        fun x hx ↦ Finset.mem_compl.mpr fun hxS ↦ (Finset.mem_compl.mp (hSTc hxS)) hx
      exact hEq ▸ hSc_mem
    exact (mem_keyRealizers_iff.mp (hreal.symm ▸ mem_modelRealizers_iff.mpr ⟨hh, hmax_eq⟩)).2

/-- **Repaired `\label{lemma-xop2}`**: a nonempty Sperner hypergraph `K` is the minimal key set
of a hypergraph Horn function `h` if and only if `implicateSets h ⊆ potentialImplicateSets K` and
every proper subset `F ∈ hypergraphUpperClosure K \ {Finset.univ}` admits `I ∈ implicateSets h`
with `(I \ F).card = 1`. -/
theorem minKeys_eq_iff_of_isAntichain_of_isHypergraphHorn {K : Finset (Finset V)}
    {h : Finset V → Bool} (hKne : K.Nonempty)
    (hKanti : IsAntichain (· ⊆ ·) (K : Set (Finset V))) (hh : IsHypergraphHorn h) :
    minKeys h = K ↔
      implicateSets h ⊆ potentialImplicateSets K ∧
        ∀ F ∈ hypergraphUpperClosure K \ {Finset.univ},
          ∃ I ∈ implicateSets h, (I \ F).card = 1 := by
  rw [minKeys_eq_iff_of_isAntichain_of_isDefiniteHorn hKne hKanti hh.isDefiniteHorn]
  refine and_congr ?_ ?_
  · constructor
    · intro hsub I hI
      rw [mem_potentialImplicateSets_iff, isPotentialImplicateSet_iff]
      intro S hS; rw [evalHornCNF_circularCNF_eq_true_iff]
      intro E hE; rcases Finset.mem_singleton.mp hE with rfl
      exact card_sdiff_ne_one_of_mem_implicateSets hI (hsub hS)
    · intro hsub S hS
      rw [mem_trueFinset_iff_of_isHypergraphHorn hh]
      intro I hI
      have hIpot := hsub hI
      rw [mem_potentialImplicateSets_iff, isPotentialImplicateSet_iff] at hIpot
      have hev := hIpot S hS; rw [evalHornCNF_circularCNF_eq_true_iff] at hev
      exact hev I (Finset.mem_singleton_self I)
  · constructor
    · intro hfalse F hF; exact isHypergraphHorn_iff_forall_false.mp hh F (hfalse F hF)
    · intro hex F hF
      obtain ⟨I, hI, hcard⟩ := hex F hF
      cases hFh : h F
      · rfl
      · exact absurd hcard (card_sdiff_ne_one_of_mem_implicateSets hI (mem_trueFinset_iff.mpr hFh))

/-- Every hypergraph Horn function `f` with `minKeys f = K` dominates
`evalHornCNF (circularCNF (potentialImplicateSets K))`. -/
theorem circularCNF_potentialImplicateSets_le_of_isHypergraphHorn_minKeys_eq
    {K : Finset (Finset V)} {f : Finset V → Bool} (hf : IsHypergraphHorn f)
    (hfK : minKeys f = K) :
    evalHornCNF (circularCNF (potentialImplicateSets K)) ≤ f := by
  have himp_sub : implicateSets f ⊆ potentialImplicateSets K := by
    intro I hI; rw [mem_potentialImplicateSets_iff, isPotentialImplicateSet_iff]; intro S hS
    have hSmax : S ∈ maxNontrivialTrueSets f := by
      rw [maxNontrivialTrueSets_eq_transversalDual_compl hf.isDefiniteHorn, hfK]; exact hS
    rw [evalHornCNF_circularCNF_eq_true_iff]
    intro E hE; rcases Finset.mem_singleton.mp hE with rfl
    exact card_sdiff_ne_one_of_mem_implicateSets hI
      (mem_trueFinset_iff.mpr (mem_maxNontrivialTrueSets_iff.mp hSmax).2.1)
  calc
    evalHornCNF (circularCNF (potentialImplicateSets K))
        ≤ evalHornCNF (circularCNF (implicateSets f)) :=
          evalHornCNF_anti (circularCNF_mono himp_sub)
    _ = hypergraphHornMajorant f := (hypergraphHornMajorant_def f).symm
    _ = f := isHypergraphHorn_iff_hypergraphHornMajorant_eq.mp hf

/-- **Repaired `\label{l-key-Horn-iff}`**: a nonempty Sperner hypergraph `K` is realized as the
minimal key set of some hypergraph Horn function if and only if
`evalHornCNF (circularCNF (potentialImplicateSets K))` realizes `K`. -/
theorem exists_isHypergraphHorn_minKeys_eq_iff {K : Finset (Finset V)} (hKne : K.Nonempty)
    (hKanti : IsAntichain (· ⊆ ·) (K : Set (Finset V))) :
    (∃ h : Finset V → Bool, IsHypergraphHorn h ∧ minKeys h = K) ↔
      minKeys (evalHornCNF (circularCNF (potentialImplicateSets K))) = K := by
  constructor
  · rintro ⟨h, hh, hhK⟩
    let g := evalHornCNF (circularCNF (potentialImplicateSets K))
    have hg : IsHypergraphHorn g := ⟨potentialImplicateSets K, rfl⟩
    rw [minKeys_eq_iff_of_isAntichain_of_isDefiniteHorn hKne hKanti hg.isDefiniteHorn]
    refine ⟨fun S hS ↦ ?_, fun F hF ↦ ?_⟩
    · rw [mem_trueFinset_iff]
      change evalHornCNF (circularCNF (potentialImplicateSets K)) S = true
      rw [evalHornCNF_circularCNF_eq_true_iff]
      intro I hI; rw [mem_potentialImplicateSets_iff, isPotentialImplicateSet_iff] at hI
      have hev := hI S hS; rw [evalHornCNF_circularCNF_eq_true_iff] at hev
      exact hev I (Finset.mem_singleton_self I)
    · have hle := circularCNF_potentialImplicateSets_le_of_isHypergraphHorn_minKeys_eq hh hhK F
      have hh_false : h F = false :=
        ((minKeys_eq_iff_of_isAntichain_of_isDefiniteHorn hKne hKanti hh.isDefiniteHorn).mp hhK).2
          F hF
      rw [hh_false] at hle
      cases hgF : g F
      · rfl
      · change g F ≤ false at hle; rw [hgF] at hle; exact absurd (hle rfl) Bool.false_ne_true
  · intro hmin
    exact ⟨evalHornCNF (circularCNF (potentialImplicateSets K)),
      ⟨potentialImplicateSets K, rfl⟩, hmin⟩

/-- Assuming `K` is nonempty, Sperner, and realized by some hypergraph Horn function,
`evalHornCNF (circularCNF (potentialImplicateSets K))` is the unique maximal minorant among all
functions dominated by every hypergraph Horn function realizing `K` (`\label{l-key-Horn-iff}`).
Moreover, this unique maximal minorant is itself hypergraph Horn and realizes `K`. -/
theorem existsUnique_max_minorant_isHypergraphHorn_minKeys_eq
    {K : Finset (Finset V)} (hKne : K.Nonempty)
    (hKanti : IsAntichain (· ⊆ ·) (K : Set (Finset V)))
    (hex : ∃ h : Finset V → Bool, IsHypergraphHorn h ∧ minKeys h = K) :
    ∃! g : Finset V → Bool,
      IsHypergraphHorn g ∧ minKeys g = K ∧
      (∀ f : Finset V → Bool, IsHypergraphHorn f → minKeys f = K → g ≤ f) ∧
      (∀ g' : Finset V → Bool,
        (∀ f : Finset V → Bool, IsHypergraphHorn f → minKeys f = K → g' ≤ f) → g' ≤ g) := by
  have hg₀_min : minKeys (evalHornCNF (circularCNF (potentialImplicateSets K))) = K :=
    (exists_isHypergraphHorn_minKeys_eq_iff hKne hKanti).mp hex
  refine ⟨evalHornCNF (circularCNF (potentialImplicateSets K)),
    ⟨⟨potentialImplicateSets K, rfl⟩, hg₀_min,
      fun _ hf hfK ↦ circularCNF_potentialImplicateSets_le_of_isHypergraphHorn_minKeys_eq hf hfK,
      fun _ hg' ↦ hg' _ ⟨potentialImplicateSets K, rfl⟩ hg₀_min⟩, ?_⟩
  rintro g ⟨-, -, hg_lb, hg_max⟩
  exact le_antisymm
    (hg_lb _ ⟨potentialImplicateSets K, rfl⟩ hg₀_min)
    (hg_max _ fun _ hf hfK ↦
      circularCNF_potentialImplicateSets_le_of_isHypergraphHorn_minKeys_eq hf hfK)

end RepairedRealizability

/-! ### 3. Standing-Hypothesis Non-Vacuity Witness -/

/-- Non-vacuity witness on `Fin 3`: `K = {{0, 1}, {0, 2}, {1, 2}}` and
`h = evalHornCNF (circularCNF {Finset.univ})` jointly satisfy `K.Nonempty`, `IsAntichain`,
`IsHypergraphHorn h`, `IsDefiniteHorn h`, `h ∅ = true`, `h {0, 1} = false`, `minKeys h = K`, and
both conditions of `\label{lemma-xop1}` and `\label{lemma-xop2}`. -/
theorem exists_nontrivial_minKeys_eq_witness_fin_three :
    ∃ (K : Finset (Finset (Fin 3))) (h : Finset (Fin 3) → Bool),
      K.Nonempty ∧ IsAntichain (· ⊆ ·) (K : Set (Finset (Fin 3))) ∧
      IsHypergraphHorn h ∧ IsDefiniteHorn h ∧ h ∅ = true ∧ h {0, 1} = false ∧
      minKeys h = K ∧
      K.transversalDual.complFamily ⊆ trueFinset h ∧
      (∀ F ∈ hypergraphUpperClosure K \ {Finset.univ}, h F = false) ∧
      implicateSets h ⊆ potentialImplicateSets K ∧
      (∀ F ∈ hypergraphUpperClosure K \ {Finset.univ},
        ∃ I ∈ implicateSets h, (I \ F).card = 1) := by
  let K : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
  let h : Finset (Fin 3) → Bool :=
    evalHornCNF (circularCNF ({Finset.univ} : Finset (Finset (Fin 3))))
  have hh_hg : IsHypergraphHorn h := ⟨{Finset.univ}, rfl⟩
  have hh_dh : IsDefiniteHorn h := hh_hg.isDefiniteHorn
  have hKne : K.Nonempty := ⟨{0, 1}, by simp [K]⟩
  have hKanti : IsAntichain (· ⊆ ·) (K : Set (Finset (Fin 3))) := by
    intro A hA B hB hne hsub
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact hne rfl | exact absurd hsub (by decide)
  have htrue : ∀ T : Finset (Fin 3), T ∈ trueFinset h ↔ (Finset.univ \ T).card ≠ 1 := by
    intro T
    rw [mem_trueFinset_iff]
    change evalHornCNF (circularCNF ({Finset.univ} : Finset (Finset (Fin 3)))) T = true ↔ _
    rw [evalHornCNF_circularCNF_eq_true_iff]
    simp only [Finset.mem_singleton, forall_eq]
  have h0_true : h ∅ = true := mem_trueFinset_iff.mp ((htrue ∅).mpr (by decide))
  have h01_false : h {0, 1} = false := by
    cases hv : h {0, 1}
    · rfl
    · exact absurd (mem_trueFinset_iff.mpr hv) (by rw [htrue]; decide)
  have hkey_dec : ∀ X : Finset (Fin 3),
      (∀ T : Finset (Fin 3), (Finset.univ \ T).card ≠ 1 → X ⊆ T → T = Finset.univ) ↔
        ({0, 1} : Finset (Fin 3)) ⊆ X ∨ ({0, 2} : Finset (Fin 3)) ⊆ X ∨
          ({1, 2} : Finset (Fin 3)) ⊆ X := by
    decide
  have hkey : ∀ X : Finset (Fin 3),
      IsKey h X ↔ ({0, 1} : Finset (Fin 3)) ⊆ X ∨ ({0, 2} : Finset (Fin 3)) ⊆ X ∨
        ({1, 2} : Finset (Fin 3)) ⊆ X := fun X ↦ by
    rw [isKey_iff_forall_mem_trueFinset hh_dh]
    simpa only [htrue] using hkey_dec X
  have hmin_dec : ∀ X : Finset (Fin 3),
      ((({0, 1} : Finset (Fin 3)) ⊆ X ∨ ({0, 2} : Finset (Fin 3)) ⊆ X ∨
          ({1, 2} : Finset (Fin 3)) ⊆ X) ∧
        ∀ X' ⊂ X, ¬ (({0, 1} : Finset (Fin 3)) ⊆ X' ∨ ({0, 2} : Finset (Fin 3)) ⊆ X' ∨
          ({1, 2} : Finset (Fin 3)) ⊆ X')) ↔
      X ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by
    decide
  have hmin : minKeys h = K := by
    ext X; rw [mem_minKeys_iff]; simpa only [hkey] using hmin_dec X
  have hxop1 := (minKeys_eq_iff_of_isAntichain_of_isDefiniteHorn hKne hKanti hh_dh).mp hmin
  have hxop2 := (minKeys_eq_iff_of_isAntichain_of_isHypergraphHorn hKne hKanti hh_hg).mp hmin
  exact ⟨K, h, hKne, hKanti, hh_hg, hh_dh, h0_true, h01_false, hmin,
    hxop1.1, hxop1.2, hxop2.1, hxop2.2⟩

end ErrataAndRealizability

end Papers.arxiv_2301_05461
