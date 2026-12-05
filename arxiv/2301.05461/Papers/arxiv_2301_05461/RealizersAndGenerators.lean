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

/-!
# Hypergraph Horn Functions: Realizers, Generators, and Basic Dualities

Paper-specific recalls, implicate-core API, key/model realizers (including Erratum 1 disproof,
repair, conjunction closure, and a nontrivial `Fin 3` witness), standard union generators, and
true/implicate duality basics corresponding to Sections 2–3 of *Hypergraph Horn Functions*
(`hypergraph_horn.tex`).

## Main declarations

- **Section 2–3 recalls (`l-E-intersection-closed`, `l-E-implicate`, `l-E-M(h)-K(h)`,
  `l-implicate-sets-are-union-closed`, `t-f^i-is-hH`)**:
  `isDefiniteHorn_iff_trueFinset_inter_closed`, `isHornImplicate_iff_mem_hornClosure_sdiff'`,
  `maxNontrivialTrueSets_eq_transversalDual_compl'`, `minKeys_eq_compl_transversalDual'`,
  `union_mem_implicateSets'`, `isHypergraphHorn_implicateDual'`.
- **Implicate core API**:
  `implicateCoreFun_subset`, `implicateCoreFun_mem_implicateSets`,
  `subset_implicateCoreFun_of_mem_implicateSets`, `implicateCoreFun_eq_self_iff`,
  `implicateCoreFun_evalHornCNF_circularCNF_eq`.
- **Key and model realizers (`l-minkey-maxtrue`, Erratum 1)**:
  `not_keyRealizers_eq_modelRealizers_chain_fin_two`,
  `keyRealizers_eq_modelRealizers_of_isAntichain`,
  `boolAnd_mem_modelRealizers`, `boolAnd_mem_keyRealizers`,
  `exists_nontrivial_keyRealizers_and_modelRealizers_fin_three`.
- **Standard generator, core, true/implicate dualities, and majorant
  (`c-E-truesets-implicatesets`, `l-E-true-set-implicate-set-basics`, `c-imp-true`)**:
  `isUnionGenerator_standardGenerator`, `standardGenerator_subset_of_isUnionGenerator`,
  `existsUnique_minimal_isUnionGenerator`,
  `mem_trueFinset_iff_hornClosure_eq_of_isDefiniteHorn`,
  `mem_implicateSets_iff_implicateCoreFun_eq`, `trueFinset_eq_of_isHypergraphHorn`,
  `mem_implicateSets_iff_forall_true_card_sdiff_ne_one`,
  `implicateSets_eq_filter_card_sdiff_ne_one`, `existsUnique_minimal_hypergraphHorn_majorant`,
  `isHypergraphHorn_iff_hypergraphHornMajorant_eq`, `evalHornCNF_circularCNF_union`,
  `isHypergraphHorn_and`.

## Notes

- **Erratum 1 (`\label{l-minkey-maxtrue}`, part (a))**: The source claims
  $\mathcal{K}^{-1}(\mathcal{H}) = \mathcal{M}^{-1}(\mathcal{H}^{dc})$ for an arbitrary
  hypergraph $\mathcal{H} \subseteq 2^V$. This fails when $\mathcal{H}$ is not Sperner: on
  `Fin 2` with $\mathcal{H} = \{\{0\}, \{0, 1\}\}$, $\mathcal{H}^{dc} = \{\{1\}\}$ is realized by
  $h = (\{0\} \to 1)$, whereas $\mathcal{K}(h) = \{\{0\}\} \neq \mathcal{H}$ (indeed
  $\mathcal{K}^{-1}(\mathcal{H}) = \emptyset$). Adding `IsAntichain (· ⊆ ·) (H : Set (Finset V))`
  repairs (a), while (b) and (c) hold unconditionally without the antichain assumption.
-/

public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Finset

/-! ### 1. Section 2–3 Structural Recalls -/

section SectionRecalls

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Boolean function $h$ is definite Horn if and only if `Finset.univ ∈ trueFinset h` and
`trueFinset h` is closed under binary intersection. -/
theorem isDefiniteHorn_iff_trueFinset_inter_closed {h : Finset V → Bool} :
    IsDefiniteHorn h ↔
      Finset.univ ∈ trueFinset h ∧
        ∀ A ∈ trueFinset h, ∀ B ∈ trueFinset h, A ∩ B ∈ trueFinset h :=
  BooleanFunction.isDefiniteHorn_iff_inter_closed

/-- For a definite Horn function $h$, $(B, v)$ is a Horn implicate of $h$ if and only if
$v \in \mathbb{T}_h(B) \setminus B$. -/
theorem isHornImplicate_iff_mem_hornClosure_sdiff' {h : Finset V → Bool} (hh : IsDefiniteHorn h)
    {B : Finset V} {v : V} :
    IsHornImplicate h (B, v) ↔ v ∈ hornClosure h B \ B :=
  BooleanFunction.isHornImplicate_iff_mem_hornClosure_sdiff hh

/-- For a definite Horn function $h$, the maximal nontrivial true sets satisfy
$\mathcal{M}(h) = \mathcal{K}(h)^{dc}$. -/
theorem maxNontrivialTrueSets_eq_transversalDual_compl' {h : Finset V → Bool}
    (hh : IsDefiniteHorn h) :
    maxNontrivialTrueSets h = (minKeys h).transversalDual.complFamily :=
  BooleanFunction.maxNontrivialTrueSets_eq_transversalDual_compl hh

/-- For a definite Horn function $h$, the minimal keys satisfy
$\mathcal{K}(h) = \mathcal{M}(h)^{cd}$. -/
theorem minKeys_eq_compl_transversalDual' {h : Finset V → Bool} (hh : IsDefiniteHorn h) :
    minKeys h = (maxNontrivialTrueSets h).complFamily.transversalDual :=
  BooleanFunction.minKeys_eq_compl_transversalDual hh

/-- For every Boolean function $f$, `implicateSets f` is closed under binary union. -/
theorem union_mem_implicateSets' {f : Finset V → Bool} {I J : Finset V}
    (hI : I ∈ implicateSets f) (hJ : J ∈ implicateSets f) :
    I ∪ J ∈ implicateSets f :=
  BooleanFunction.union_mem_implicateSets hI hJ

/-- For every Boolean function $f$, its implicate dual `implicateDual f` is hypergraph Horn. -/
theorem isHypergraphHorn_implicateDual' (f : Finset V → Bool) :
    IsHypergraphHorn (implicateDual f) :=
  BooleanFunction.isHypergraphHorn_implicateDual f

end SectionRecalls

/-! ### 2. Implicate Core API -/

section ImplicateCoreFunAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `implicateCoreFun f S` is contained in `S`. -/
theorem implicateCoreFun_subset (f : Finset V → Bool) (S : Finset V) :
    implicateCoreFun f S ⊆ S :=
  Finset.sup_le fun _ hI ↦ (Finset.mem_filter.mp hI).2

private lemma sup_mem_implicateSets_fun {f : Finset V → Bool} {S : Finset (Finset V)}
    (hS : S ⊆ implicateSets f) : S.sup id ∈ implicateSets f := by
  induction S using Finset.induction_on with
  | empty => simpa using empty_mem_implicateSets f
  | insert I s _ ih =>
    rw [Finset.sup_insert, id_eq]
    exact union_mem_implicateSets (hS (Finset.mem_insert_self I s))
      (ih fun J hJ ↦ hS (Finset.mem_insert_of_mem hJ))

/-- `implicateCoreFun f S` belongs to `implicateSets f`. -/
theorem implicateCoreFun_mem_implicateSets (f : Finset V → Bool) (S : Finset V) :
    implicateCoreFun f S ∈ implicateSets f :=
  sup_mem_implicateSets_fun (Finset.filter_subset _ _)

/-- Every implicate set `I ∈ implicateSets f` with `I ⊆ S` is contained in
`implicateCoreFun f S`. -/
theorem subset_implicateCoreFun_of_mem_implicateSets {f : Finset V → Bool} {I S : Finset V}
    (hI : I ∈ implicateSets f) (hIS : I ⊆ S) : I ⊆ implicateCoreFun f S :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hI, hIS⟩)

/-- `implicateCoreFun f S = S` if and only if `S ∈ implicateSets f`. -/
theorem implicateCoreFun_eq_self_iff {f : Finset V → Bool} {S : Finset V} :
    implicateCoreFun f S = S ↔ S ∈ implicateSets f :=
  ⟨fun hEq ↦ hEq ▸ implicateCoreFun_mem_implicateSets f S, fun hS ↦
    Finset.Subset.antisymm (implicateCoreFun_subset f S)
      (subset_implicateCoreFun_of_mem_implicateSets hS Subset.rfl)⟩

/-- On circular CNFs, `implicateCoreFun` coincides with `BooleanFunction.implicateCore`. -/
@[simp]
theorem implicateCoreFun_evalHornCNF_circularCNF_eq (H : Finset (Finset V)) (S : Finset V) :
    implicateCoreFun (evalHornCNF (circularCNF H)) S = implicateCore H S := by
  rw [implicateCoreFun_def, implicateCore_def]

end ImplicateCoreFunAPI

/-! ### 3. Key and Model Realizers (Erratum 1 and Non-Vacuity) -/

section RealizerLemmas

private lemma transversalDual_eq_singleton_zero_fin_two {F : Finset (Finset (Fin 2))}
    (htr : ∀ T : Finset (Fin 2), F.IsTransversal T ↔ (0 : Fin 2) ∈ T) :
    F.transversalDual = {{0}} := by
  ext T
  rw [mem_transversalDual_iff, isMinimalTransversal_iff, htr, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, hmin⟩
    by_contra hne
    have hssub : ({0} : Finset (Fin 2)) ⊂ T :=
      (Finset.singleton_subset_iff.mpr h0).ssubset_of_ne (Ne.symm hne)
    exact hmin {0} hssub ((htr {0}).mpr (Finset.mem_singleton_self 0))
  · rintro rfl
    refine ⟨Finset.mem_singleton_self 0, fun T' hssub hT' ↦ ?_⟩
    rw [htr] at hT'
    exact hssub.ne (Finset.Subset.antisymm hssub.subset (Finset.singleton_subset_iff.mpr hT'))

/-- **Erratum 1 disproof**: on `Fin 2` with the non-Sperner chain `H = {{0}, {0, 1}}`,
`keyRealizers H ≠ modelRealizers H.transversalDual.complFamily`. Specifically, `h = ({0} → 1)`
has `maxNontrivialTrueSets h = {{1}} = H.transversalDual.complFamily`, while `minKeys h = {{0}}`. -/
theorem not_keyRealizers_eq_modelRealizers_chain_fin_two :
    keyRealizers ({{0}, {0, 1}} : Finset (Finset (Fin 2))) ≠
      modelRealizers ({{0}, {0, 1}} : Finset (Finset (Fin 2))).transversalDual.complFamily := by
  let H : Finset (Finset (Fin 2)) := {{0}, {0, 1}}
  let h : Finset (Fin 2) → Bool := evalHornCNF ({({0}, 1)} : Finset (Finset (Fin 2) × Fin 2))
  have hh : IsDefiniteHorn h :=
    ⟨{({0}, 1)}, fun c hc ↦ by rw [Finset.mem_singleton] at hc; subst hc; simp, rfl⟩
  have htrH : ∀ T : Finset (Fin 2), H.IsTransversal T ↔ (0 : Fin 2) ∈ T := by
    intro T
    rw [isTransversal_iff]
    constructor
    · intro hT
      obtain ⟨x, hx⟩ := hT {0} (Finset.mem_insert_self _ _)
      rw [Finset.mem_inter, Finset.mem_singleton] at hx
      exact hx.2 ▸ hx.1
    · intro h0 E hE
      refine ⟨0, Finset.mem_inter.mpr ⟨h0, ?_⟩⟩
      rcases Finset.mem_insert.mp hE with rfl | hE1
      · simp
      · rw [Finset.mem_singleton] at hE1
        rw [hE1]
        simp
  have htdH : H.transversalDual = {{0}} := transversalDual_eq_singleton_zero_fin_two htrH
  have htdc : H.transversalDual.complFamily = {{1}} := by
    have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by ext x; fin_cases x <;> simp
    rw [htdH, Finset.complFamily_singleton, hc]
  have htrue : ∀ T : Finset (Fin 2), T ∈ trueFinset h ↔ ((0 : Fin 2) ∈ T → (1 : Fin 2) ∈ T) := by
    intro T
    rw [mem_trueFinset_iff]
    have hdef : h = evalHornCNF ({({0}, 1)} : Finset (Finset (Fin 2) × Fin 2)) := rfl
    rw [hdef, evalHornCNF_eq_true_iff]
    simp only [Finset.mem_singleton, forall_eq, Finset.singleton_subset_iff]
  have hkey : ∀ K : Finset (Fin 2), IsKey h K ↔ (0 : Fin 2) ∈ K := by
    intro K
    rw [isKey_iff_forall_mem_trueFinset hh]
    constructor
    · intro hall
      by_contra h0
      have h1_true : ({1} : Finset (Fin 2)) ∈ trueFinset h :=
        (htrue {1}).mpr fun h01 ↦ by simp at h01
      have hKsub : K ⊆ {1} := fun x hx ↦ by
        fin_cases x
        · exact absurd hx h0
        · simp
      have hEq : ({1} : Finset (Fin 2)) = Finset.univ := hall {1} h1_true hKsub
      have h01 : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := hEq ▸ Finset.mem_univ 0
      simp at h01
    · intro h0 T hT hKT
      have h1 : (1 : Fin 2) ∈ T := ((htrue T).mp hT) (hKT h0)
      exact Finset.eq_univ_of_forall fun x ↦ by
        fin_cases x
        · exact hKT h0
        · exact h1
  have hminKeys : minKeys h = {{0}} := by
    ext K
    rw [mem_minKeys_iff, hkey, Finset.mem_singleton]
    constructor
    · rintro ⟨h0, hmin⟩
      by_contra hne
      have hssub : ({0} : Finset (Fin 2)) ⊂ K :=
        (Finset.singleton_subset_iff.mpr h0).ssubset_of_ne (Ne.symm hne)
      exact hmin {0} hssub ((hkey {0}).mpr (Finset.mem_singleton_self 0))
    · rintro rfl
      refine ⟨Finset.mem_singleton_self 0, fun K' hssub hK' ↦ ?_⟩
      rw [hkey] at hK'
      exact hssub.ne (Finset.Subset.antisymm hssub.subset (Finset.singleton_subset_iff.mpr hK'))
  have htrK : ∀ T : Finset (Fin 2), (minKeys h).IsTransversal T ↔ (0 : Fin 2) ∈ T := by
    intro T
    rw [hminKeys, isTransversal_iff]
    constructor
    · intro hT
      obtain ⟨x, hx⟩ := hT {0} (Finset.mem_singleton_self _)
      rw [Finset.mem_inter, Finset.mem_singleton] at hx
      exact hx.2 ▸ hx.1
    · intro h0 E hE
      rw [Finset.mem_singleton] at hE
      subst hE
      exact ⟨0, Finset.mem_inter.mpr ⟨h0, Finset.mem_singleton_self 0⟩⟩
  have hmaxModels : maxNontrivialTrueSets h = H.transversalDual.complFamily := by
    rw [maxNontrivialTrueSets_eq_transversalDual_compl hh,
      transversalDual_eq_singleton_zero_fin_two htrK, ← htdH, htdc]
  intro hEq
  have hmem_m : h ∈ modelRealizers H.transversalDual.complFamily :=
    mem_modelRealizers_iff.mpr ⟨hh, hmaxModels⟩
  have hmem_k : h ∈ keyRealizers H := hEq ▸ hmem_m
  have h01 : ({0, 1} : Finset (Fin 2)) ∈ minKeys h :=
    (mem_keyRealizers_iff.mp hmem_k).2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [hminKeys, Finset.mem_singleton] at h01
  have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := h01 ▸ by simp
  simp at h1

/-- **Erratum 1 repaired**: when `H` is a Sperner antichain under inclusion, the definite Horn
realizers of `H` as minimal keys coincide with the definite Horn realizers of
`H.transversalDual.complFamily` as maximal nontrivial true sets. -/
theorem keyRealizers_eq_modelRealizers_of_isAntichain {V : Type*} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hH : IsAntichain (· ⊆ ·) (H : Set (Finset V))) :
    keyRealizers H = modelRealizers H.transversalDual.complFamily := by
  ext h
  simp only [mem_keyRealizers_iff, mem_modelRealizers_iff]
  refine and_congr_right fun hh ↦ ⟨fun hmin ↦ ?_, fun hmax ↦ ?_⟩
  · rw [maxNontrivialTrueSets_eq_transversalDual_compl hh, hmin]
  · rw [minKeys_eq_compl_transversalDual hh, hmax,
      transversalDual_compl_compl_transversalDual_of_isAntichain hH]

private lemma isDefiniteHorn_and {V : Type*} [DecidableEq V]
    {f g : Finset V → Bool} (hf : IsDefiniteHorn f) (hg : IsDefiniteHorn g) :
    IsDefiniteHorn (fun X ↦ f X && g X) := by
  obtain ⟨Φ₁, hΦ₁, rfl⟩ := isDefiniteHorn_iff.mp hf
  obtain ⟨Φ₂, hΦ₂, rfl⟩ := isDefiniteHorn_iff.mp hg
  refine isDefiniteHorn_iff.mpr ⟨Φ₁ ∪ Φ₂, fun c hc ↦ ?_, (evalHornCNF_union Φ₁ Φ₂).symm⟩
  rcases Finset.mem_union.mp hc with hc₁ | hc₂
  · exact hΦ₁ c hc₁
  · exact hΦ₂ c hc₂

private lemma exists_subset_maxNontrivialTrueSets_of_ne_univ {V : Type*} [Fintype V]
    {f : Finset V → Bool} {T : Finset V} (hTne : T ≠ Finset.univ) (hT : f T = true) :
    ∃ M ∈ maxNontrivialTrueSets f, T ⊆ M := by
  classical
  let S : Finset (Finset V) :=
    Finset.univ.filter fun M ↦ T ⊆ M ∧ M ≠ Finset.univ ∧ f M = true
  have hSne : S.Nonempty := ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, hTne, hT⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := S.exists_max_image Finset.card hSne
  rw [Finset.mem_filter] at hMS
  obtain ⟨-, hTM, hMne, hMtrue⟩ := hMS
  refine ⟨M, mem_maxNontrivialTrueSets_iff.mpr ⟨hMne, hMtrue, fun T' hssub hT'ne ↦ ?_⟩, hTM⟩
  cases hT' : f T'
  · rfl
  · have hT'S : T' ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTM.trans hssub.subset, hT'ne, hT'⟩
    exact absurd (Finset.card_lt_card hssub) (Nat.not_lt_of_ge (hMmax T' hT'S))

/-- The set `modelRealizers H` is closed under pointwise Boolean conjunction, unconditionally for
every hypergraph `H`. -/
theorem boolAnd_mem_modelRealizers {V : Type*} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} {f g : Finset V → Bool}
    (hf : f ∈ modelRealizers H) (hg : g ∈ modelRealizers H) :
    (fun X ↦ f X && g X) ∈ modelRealizers H := by
  obtain ⟨hf_dh, hf_eq⟩ := mem_modelRealizers_iff.mp hf
  obtain ⟨hg_dh, hg_eq⟩ := mem_modelRealizers_iff.mp hg
  refine mem_modelRealizers_iff.mpr ⟨isDefiniteHorn_and hf_dh hg_dh, ?_⟩
  have hsub : H ⊆ maxNontrivialTrueSets (fun X ↦ f X && g X) := by
    intro M hM
    have hMf := mem_maxNontrivialTrueSets_iff.mp (hf_eq ▸ hM)
    have hMg := mem_maxNontrivialTrueSets_iff.mp (hg_eq ▸ hM)
    refine mem_maxNontrivialTrueSets_iff.mpr ⟨hMf.1, ?_, fun T' hssub hT'ne ↦ ?_⟩
    · simp [hMf.2.1, hMg.2.1]
    · simp [hMf.2.2 T' hssub hT'ne]
  refine Finset.Subset.antisymm (fun T hT ↦ ?_) hsub
  obtain ⟨hTne, hTfg, -⟩ := mem_maxNontrivialTrueSets_iff.mp hT
  simp only [Bool.and_eq_true] at hTfg
  obtain ⟨M, hMf, hTM⟩ := exists_subset_maxNontrivialTrueSets_of_ne_univ hTne hTfg.1
  have hMH : M ∈ H := hf_eq ▸ hMf
  have hMfg : M ∈ maxNontrivialTrueSets (fun X ↦ f X && g X) := hsub hMH
  have hanti := isAntichain_maxNontrivialTrueSets (fun X ↦ f X && g X)
  have hEq : T = M := hanti.eq hT hMfg hTM
  exact hEq ▸ hMH

/-- The set `keyRealizers H` is closed under pointwise Boolean conjunction, unconditionally for
every hypergraph `H`. -/
theorem boolAnd_mem_keyRealizers {V : Type*} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} {f g : Finset V → Bool}
    (hf : f ∈ keyRealizers H) (hg : g ∈ keyRealizers H) :
    (fun X ↦ f X && g X) ∈ keyRealizers H := by
  have hH : IsAntichain (· ⊆ ·) (H : Set (Finset V)) :=
    (mem_keyRealizers_iff.mp hf).2 ▸ isAntichain_minKeys f
  have hEq := keyRealizers_eq_modelRealizers_of_isAntichain hH
  rw [hEq] at hf hg ⊢
  exact boolAnd_mem_modelRealizers hf hg

private lemma minKeys_eq_singleton_pair_fin_three {h : Finset (Fin 3) → Bool}
    (hkey : ∀ K : Finset (Fin 3), IsKey h K ↔ ({0, 1} : Finset (Fin 3)) ⊆ K) :
    minKeys h = {{0, 1}} := by
  ext K
  rw [mem_minKeys_iff, hkey, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hmin⟩
    by_contra hne
    exact hmin {0, 1} (hsub.ssubset_of_ne (Ne.symm hne)) ((hkey {0, 1}).mpr Subset.rfl)
  · rintro rfl
    refine ⟨Subset.rfl, fun K' hssub hK' ↦ ?_⟩
    rw [hkey] at hK'
    exact hssub.ne (Finset.Subset.antisymm hssub.subset hK')

/-- Non-vacuity witness on `Fin 3`: for the nonempty Sperner hypergraph `H = {{0, 1}}`, there exist
distinct definite Horn functions `f ≠ g` belonging to both `keyRealizers H` and
`modelRealizers H.transversalDual.complFamily`. -/
theorem exists_nontrivial_keyRealizers_and_modelRealizers_fin_three :
    ∃ (H : Finset (Finset (Fin 3))) (f g : Finset (Fin 3) → Bool),
      H.Nonempty ∧ IsAntichain (· ⊆ ·) (H : Set (Finset (Fin 3))) ∧ f ≠ g ∧
        f ∈ keyRealizers H ∧ g ∈ keyRealizers H ∧
        f ∈ modelRealizers H.transversalDual.complFamily ∧
        g ∈ modelRealizers H.transversalDual.complFamily := by
  let H : Finset (Finset (Fin 3)) := {{0, 1}}
  let Φ₁ : Finset (Finset (Fin 3) × Fin 3) := {({0, 1}, 2)}
  let Φ₂ : Finset (Finset (Fin 3) × Fin 3) := {({0, 1}, 2), (∅, 2)}
  let f : Finset (Fin 3) → Bool := evalHornCNF Φ₁
  let g : Finset (Fin 3) → Bool := evalHornCNF Φ₂
  have hf_dh : IsDefiniteHorn f :=
    ⟨Φ₁, fun c hc ↦ by rw [Finset.mem_singleton] at hc; subst hc; simp, rfl⟩
  have hg_dh : IsDefiniteHorn g := ⟨Φ₂, fun c hc ↦ by
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · simp
    · rw [Finset.mem_singleton] at hc'; subst hc'; simp, rfl⟩
  have hH_anti : IsAntichain (· ⊆ ·) (H : Set (Finset (Fin 3))) := by
    intro A hA B hB hne _
    rw [Finset.mem_coe, Finset.mem_singleton] at hA hB
    exact hne (hA.trans hB.symm)
  have hf_true : ∀ T : Finset (Fin 3), T ∈ trueFinset f ↔ ({0, 1} ⊆ T → (2 : Fin 3) ∈ T) := by
    intro T
    rw [mem_trueFinset_iff]
    change evalHornCNF Φ₁ T = true ↔ _
    rw [evalHornCNF_eq_true_iff]
    simp [Φ₁]
  have hg_true : ∀ T : Finset (Fin 3),
      T ∈ trueFinset g ↔ (({0, 1} ⊆ T → (2 : Fin 3) ∈ T) ∧ (2 : Fin 3) ∈ T) := by
    intro T
    rw [mem_trueFinset_iff]
    change evalHornCNF Φ₂ T = true ↔ _
    rw [evalHornCNF_eq_true_iff]
    simp [Φ₂]
  have hf_mem_k : f ∈ keyRealizers H :=
    mem_keyRealizers_iff.mpr ⟨hf_dh, minKeys_eq_singleton_pair_fin_three fun K ↦ by
      rw [isKey_iff_forall_mem_trueFinset hf_dh]; simp only [hf_true]; revert K; decide⟩
  have hg_mem_k : g ∈ keyRealizers H :=
    mem_keyRealizers_iff.mpr ⟨hg_dh, minKeys_eq_singleton_pair_fin_three fun K ↦ by
      rw [isKey_iff_forall_mem_trueFinset hg_dh]; simp only [hg_true]; revert K; decide⟩
  have hEq := keyRealizers_eq_modelRealizers_of_isAntichain hH_anti
  refine ⟨H, f, g, ⟨{0, 1}, Finset.mem_singleton_self _⟩, hH_anti, fun hfg ↦ ?_,
    hf_mem_k, hg_mem_k, hEq ▸ hf_mem_k, hEq ▸ hg_mem_k⟩
  have hval : f ∅ = g ∅ := congrFun hfg ∅
  revert hval
  decide

end RealizerLemmas

/-! ### 4. Standard Generator, Core, True/Implicate Dualities, and Conjunction Closure -/

section GeneratorsAndBasics

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sup_mem_implicateSets_of_subset {f : Finset V → Bool} {S : Finset (Finset V)}
    (hS : S ⊆ implicateSets f) : S.sup id ∈ implicateSets f := by
  induction S using Finset.induction_on with
  | empty => simpa using empty_mem_implicateSets f
  | insert I s _ ih =>
    rw [Finset.sup_insert, id_eq]
    exact union_mem_implicateSets (hS (Finset.mem_insert_self I s))
      (ih fun J hJ ↦ hS (Finset.mem_insert_of_mem hJ))

omit [Fintype V] in
private lemma sup_mem_unionClosure {G S : Finset (Finset V)} (hS : ∀ J ∈ S, J ∈ G.unionClosure) :
    S.sup id ∈ G.unionClosure := by
  induction S using Finset.induction_on with
  | empty => simpa using empty_mem_unionClosure G
  | insert J s _ ih =>
    rw [Finset.sup_insert, id_eq]
    exact union_mem_unionClosure (hS J (Finset.mem_insert_self J s))
      (ih fun K hK ↦ hS K (Finset.mem_insert_of_mem hK))

/-- The standard generator `standardGenerator f` is a union generator of `implicateSets f`. -/
theorem isUnionGenerator_standardGenerator (f : Finset V → Bool) :
    IsUnionGenerator (standardGenerator f) (implicateSets f) := by
  have hsub : standardGenerator f ⊆ implicateSets f := fun _ hI ↦
    (mem_standardGenerator_iff.mp hI).1
  rw [isUnionGenerator_iff]
  refine ⟨hsub, Finset.Subset.antisymm (fun S hS ↦ ?_) fun I hI ↦ ?_⟩
  · obtain ⟨F, hF, rfl⟩ := mem_unionClosure_iff.mp hS
    exact sup_mem_implicateSets_of_subset (hF.trans hsub)
  · have hind : ∀ n : ℕ, ∀ I : Finset V, I.card = n →
        I ∈ implicateSets f → I ∈ (standardGenerator f).unionClosure := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro I hcard hI
        by_cases hG : I ∈ standardGenerator f
        · exact subset_unionClosure (standardGenerator f) hG
        · have hnot := (mem_standardGenerator_iff.not.mp hG)
          push Not at hnot
          obtain ⟨S, hSsub, rfl⟩ := hnot hI
          refine sup_mem_unionClosure fun J hJ ↦ ?_
          have hJ_erase := hSsub hJ
          rw [Finset.mem_erase] at hJ_erase
          have hJ_lt : J.card < n := by
            rw [← hcard]
            exact Finset.card_lt_card ((Finset.le_sup (f := id) hJ).ssubset_of_ne hJ_erase.1)
          exact ih J.card hJ_lt J rfl hJ_erase.2
    exact hind I.card I rfl hI

/-- Every union generator `G` of `implicateSets f` contains `standardGenerator f`. -/
theorem standardGenerator_subset_of_isUnionGenerator {f : Finset V → Bool}
    {G : Finset (Finset V)} (hG : IsUnionGenerator G (implicateSets f)) :
    standardGenerator f ⊆ G := by
  obtain ⟨hGsub, hGun⟩ := isUnionGenerator_iff.mp hG
  intro I hI
  obtain ⟨hIimp, hnot⟩ := mem_standardGenerator_iff.mp hI
  by_contra hIG
  obtain ⟨S, hSG, rfl⟩ := mem_unionClosure_iff.mp (hGun.symm ▸ hIimp)
  refine hnot ⟨S, fun J hJ ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hIG (hEq ▸ hSG hJ), ?_⟩, rfl⟩
  exact hGsub (hSG hJ)

/-- `standardGenerator f` is the unique inclusion-minimal union generator of `implicateSets f`. -/
theorem existsUnique_minimal_isUnionGenerator (f : Finset V → Bool) :
    ∃! G : Finset (Finset V),
      IsUnionGenerator G (implicateSets f) ∧
        ∀ G' : Finset (Finset V), IsUnionGenerator G' (implicateSets f) → G ⊆ G' := by
  refine ⟨standardGenerator f,
    ⟨isUnionGenerator_standardGenerator f, fun _ hG' ↦
      standardGenerator_subset_of_isUnionGenerator hG'⟩,
    fun G ⟨hG, hmin⟩ ↦ ?_⟩
  exact Finset.Subset.antisymm (hmin (standardGenerator f) (isUnionGenerator_standardGenerator f))
    (standardGenerator_subset_of_isUnionGenerator hG)

/-- For a definite Horn function `f`, `T` is a true set of `f` if and only if
`hornClosure f T = T`. -/
theorem mem_trueFinset_iff_hornClosure_eq_of_isDefiniteHorn {f : Finset V → Bool}
    (hf : IsDefiniteHorn f) {T : Finset V} :
    T ∈ trueFinset f ↔ hornClosure f T = T :=
  (hornClosure_eq_self_iff hf).symm

/-- For an arbitrary Boolean function `f`, `I` is an implicate set of `f` if and only if
`implicateCoreFun f I = I`. -/
theorem mem_implicateSets_iff_implicateCoreFun_eq {f : Finset V → Bool} {I : Finset V} :
    I ∈ implicateSets f ↔ implicateCoreFun f I = I :=
  implicateCoreFun_eq_self_iff.symm

/-- For a hypergraph Horn function `h`, `trueFinset h` consists precisely of all subsets `T`
satisfying `(I \ T).card ≠ 1` for every `I ∈ implicateSets h`. -/
theorem trueFinset_eq_of_isHypergraphHorn {h : Finset V → Bool} (hh : IsHypergraphHorn h) :
    trueFinset h = Finset.univ.filter fun T ↦ ∀ I ∈ implicateSets h, (I \ T).card ≠ 1 := by
  ext T
  simp [mem_trueFinset_iff_of_isHypergraphHorn hh]

/-- For an arbitrary Boolean function `h`, `I` is an implicate set of `h` if and only if
`(I \ S).card ≠ 1` for every true set `S ∈ trueFinset h`. -/
theorem mem_implicateSets_iff_forall_true_card_sdiff_ne_one {h : Finset V → Bool} {I : Finset V} :
    I ∈ implicateSets h ↔ ∀ S ∈ trueFinset h, (I \ S).card ≠ 1 := by
  refine ⟨fun hI S hS ↦ card_sdiff_ne_one_of_mem_implicateSets hI hS, fun hall ↦ ?_⟩
  rw [mem_implicateSets_iff, isImplicateSet_iff]
  intro v hv
  rw [isHornImplicate_iff]
  refine ⟨Finset.notMem_erase v I, fun T hT hsub ↦ ?_⟩
  by_contra hvT
  have hEq : I \ T = {v} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨fun ⟨hxI, hxT⟩ ↦ ?_, fun hxv ↦ hxv ▸ ⟨hv, hvT⟩⟩
    by_contra hxv
    exact hxT (hsub (Finset.mem_erase.mpr ⟨hxv, hxI⟩))
  exact hall T hT (by rw [hEq, Finset.card_singleton])

/-- For an arbitrary Boolean function `h`, `implicateSets h` consists precisely of all subsets `I`
satisfying `(I \ T).card ≠ 1` for every `T ∈ trueFinset h`. -/
theorem implicateSets_eq_filter_card_sdiff_ne_one (h : Finset V → Bool) :
    implicateSets h = Finset.univ.filter fun I ↦ ∀ T ∈ trueFinset h, (I \ T).card ≠ 1 := by
  ext I
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, mem_implicateSets_iff_forall_true_card_sdiff_ne_one]

omit [Fintype V] in
/-- Every Boolean function `f` is dominated by its unique minimal hypergraph Horn majorant
`hypergraphHornMajorant f`. -/
theorem existsUnique_minimal_hypergraphHorn_majorant [Finite V] (f : Finset V → Bool) :
    ∃! g : Finset V → Bool,
      IsHypergraphHorn g ∧ f ≤ g ∧
        ∀ g' : Finset V → Bool, IsHypergraphHorn g' → f ≤ g' → g ≤ g' := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨hypergraphHornMajorant f,
    ⟨isHypergraphHorn_hypergraphHornMajorant f, le_hypergraphHornMajorant f,
      fun _ hg' hle ↦ hypergraphHornMajorant_minimal hg' hle⟩,
    ?_⟩
  rintro g ⟨hg, hfg, hmin⟩
  exact le_antisymm
    (hmin (hypergraphHornMajorant f) (isHypergraphHorn_hypergraphHornMajorant f)
      (le_hypergraphHornMajorant f))
    (hypergraphHornMajorant_minimal hg hfg)

/-- A Boolean function `f` is hypergraph Horn if and only if `hypergraphHornMajorant f = f`. -/
theorem isHypergraphHorn_iff_hypergraphHornMajorant_eq {f : Finset V → Bool} :
    IsHypergraphHorn f ↔ hypergraphHornMajorant f = f :=
  ⟨fun hf ↦ le_antisymm (hypergraphHornMajorant_minimal hf le_rfl) (le_hypergraphHornMajorant f),
    fun hEq ↦ hEq ▸ isHypergraphHorn_hypergraphHornMajorant f⟩

end GeneratorsAndBasics

section CircularUnion

variable {V : Type*} [DecidableEq V]

/-- Evaluating the circular CNF of `H₁ ∪ H₂` is the pointwise Boolean conjunction of evaluating
the circular CNFs of `H₁` and `H₂`. -/
theorem evalHornCNF_circularCNF_union (H₁ H₂ : Finset (Finset V)) :
    evalHornCNF (circularCNF (H₁ ∪ H₂)) =
      fun X ↦ evalHornCNF (circularCNF H₁) X && evalHornCNF (circularCNF H₂) X := by
  rw [circularCNF_union, evalHornCNF_union]

/-- Hypergraph Horn functions are closed under pointwise Boolean conjunction. -/
theorem isHypergraphHorn_and {h₁ h₂ : Finset V → Bool}
    (hh₁ : IsHypergraphHorn h₁) (hh₂ : IsHypergraphHorn h₂) :
    IsHypergraphHorn (fun X ↦ h₁ X && h₂ X) := by
  obtain ⟨H₁, rfl⟩ := hh₁
  obtain ⟨H₂, rfl⟩ := hh₂
  exact ⟨H₁ ∪ H₂, (evalHornCNF_circularCNF_union H₁ H₂).symm⟩

end CircularUnion

end Papers.arxiv_2301_05461
