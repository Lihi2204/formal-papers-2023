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

public import PaperLib.Combinatorics.Matroid.CircuitAxioms
public import Mathlib.Combinatorics.Matroid.Circuit
public import Papers.arxiv_2301_05461.Defs
public import Papers.arxiv_2301_05461.RealizersAndGenerators

/-!
# Hypergraph Horn Functions: Characterizations, Minimal Representations, and Matroid Circuits

Structural characterizations of hypergraph Horn functions, minimal circular CNF representations
via standard generators, involutivity of implicate duality, and equivalence of the matroid circuit
axioms `\eqref{CC}` with Mathlib's `Matroid`, corresponding to Section 4 of *Hypergraph Horn
Functions* (`hypergraph_horn.tex`).

## Main declarations

- **False-set and Mac Lane–Steinitz exchange characterizations (`\label{t-(b)<=>(c)}`,
  `\label{t-hH-characterization}`)**:
  `hypergraphHornMajorant_eq_iff_forall_false`, `isHypergraphHorn_iff_exchange`,
  `isHypergraphHorn_iff_implicate_exchange`.
- **Minimal circular representations (`\label{lem:minrep}`)**:
  `notMem_empty_of_isMinimalCircularRep`,
  `exists_replace_mem_standardGenerator_of_isMinimalCircularRep`,
  `exists_minimalCircularRep_subset_standardGenerator`,
  `evalHornCNF_circularCNF_standardGenerator_eq`.
- **Implicate duality involutivity and main TFAE (`\label{t-ii=o}`, `\label{t-MAIN-hH}`,
  `\label{c-E-hH-is-idual}`)**:
  `implicateDual_implicateDual_eq_hypergraphHornMajorant`,
  `implicateDual_implicateDual_of_isHypergraphHorn`, `hypergraphHorn_five_tfae`,
  `hypergraphHorn_tfae`, `bijOn_implicateDual_isHypergraphHorn`,
  `exists_implicateDual_eq_of_isHypergraphHorn`.
- **Matroid circuit axiom equivalence (`\eqref{CC}`)**:
  `isMatroidCircuitFamily_iff_exists_matroid`, `circuitAxiomC_iff_exists_nonempty_matroid`.
-/

public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Finset

/-! ### 1. False-Set and Mac Lane–Steinitz Exchange Characterizations -/

section Characterizations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For an arbitrary Boolean function `f`, `hypergraphHornMajorant f = f` if and only if every
false set `F` of `f` admits an implicate set `I ∈ implicateSets f` with `(I \ F).card = 1`. -/
theorem hypergraphHornMajorant_eq_iff_forall_false {f : Finset V → Bool} :
    hypergraphHornMajorant f = f ↔
      ∀ F : Finset V, f F = false → ∃ I ∈ implicateSets f, (I \ F).card = 1 := by
  rw [← isHypergraphHorn_iff_hypergraphHornMajorant_eq, isHypergraphHorn_iff_forall_false]

/-- **Generalized Mac Lane–Steinitz exchange characterization**: a definite Horn function `h` is
hypergraph Horn if and only if every false set `F` of `h` has an element
`u ∈ hornClosure h F \ F` satisfying `v ∈ hornClosure h (insert u (F.erase v))` whenever `v ∈ F`
and `h (F.erase v) = true`. -/
theorem isHypergraphHorn_iff_exchange {h : Finset V → Bool} (hh : IsDefiniteHorn h) :
    IsHypergraphHorn h ↔
      ∀ F : Finset V, h F = false →
        ∃ u ∈ hornClosure h F \ F,
          ∀ v ∈ F, h (F.erase v) = true → v ∈ hornClosure h (insert u (F.erase v)) := by
  constructor
  · intro hh_hg F hF
    obtain ⟨I, hI, hcard⟩ := isHypergraphHorn_iff_forall_false.mp hh_hg F hF
    obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨huI, huF⟩ := Finset.mem_sdiff.mp (huEq ▸ Finset.mem_singleton_self u)
    have hIu_sub : I.erase u ⊆ F := fun x hx ↦ by
      obtain ⟨hx_ne, hxI⟩ := Finset.mem_erase.mp hx
      by_contra hxF
      exact hx_ne (Finset.mem_singleton.mp (huEq ▸ Finset.mem_sdiff.mpr ⟨hxI, hxF⟩))
    have hu_cl : u ∈ hornClosure h F :=
      hornClosure_mono h hIu_sub ((mem_implicateSets_iff_forall_mem_hornClosure hh).mp hI u huI)
    refine ⟨u, Finset.mem_sdiff.mpr ⟨hu_cl, huF⟩, fun v hvF hv_true ↦ ?_⟩
    have hvI : v ∈ I := by
      by_contra hvI
      have hdiff : I \ F.erase v = {u} := by
        rw [← huEq]; ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
        exact ⟨fun ⟨hxI, hx⟩ ↦ ⟨hxI, fun hxF ↦ hx ⟨fun hxv ↦ hvI (hxv ▸ hxI), hxF⟩⟩,
          fun ⟨hxI, hxF⟩ ↦ ⟨hxI, fun ⟨_, hxF'⟩ ↦ hxF hxF'⟩⟩
      exact card_sdiff_ne_one_of_mem_implicateSets hI (mem_trueFinset_iff.mpr hv_true)
        (by rw [hdiff, Finset.card_singleton])
    have hIv_sub : I.erase v ⊆ insert u (F.erase v) := fun x hx ↦ by
      obtain ⟨hx_ne, hxI⟩ := Finset.mem_erase.mp hx
      by_cases hxF : x ∈ F
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx_ne, hxF⟩)
      · have hxu : x = u := Finset.mem_singleton.mp (huEq ▸ Finset.mem_sdiff.mpr ⟨hxI, hxF⟩)
        subst hxu
        exact Finset.mem_insert_self x _
    exact hornClosure_mono h hIv_sub ((mem_implicateSets_iff_forall_mem_hornClosure hh).mp hI v hvI)
  · intro hexch
    by_contra hnot
    have hne : hypergraphHornMajorant h ≠ h :=
      fun hEq ↦ hnot (isHypergraphHorn_iff_hypergraphHornMajorant_eq.mpr hEq)
    let S : Finset (Finset V) :=
      (trueFinset (hypergraphHornMajorant h)).filter fun F ↦ h F = false
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hemp
      apply hne; rw [← trueFinset_inj]
      refine Finset.Subset.antisymm (fun F hF ↦ ?_)
        (le_iff_trueFinset_subset.mp (le_hypergraphHornMajorant h))
      cases hFh : h F
      · exact absurd (Finset.mem_filter.mpr ⟨hF, hFh⟩) (hemp F)
      · exact mem_trueFinset_iff.mpr hFh
    obtain ⟨F, hFS, hFmin⟩ := S.exists_min_image Finset.card hSne
    obtain ⟨hFmaj, hFfalse⟩ := Finset.mem_filter.mp hFS
    obtain ⟨u, hu_sdiff, hu_exch⟩ := hexch F hFfalse
    obtain ⟨hu_cl, huF⟩ := Finset.mem_sdiff.mp hu_sdiff
    have hI_imp : insert u F ∈ implicateSets h := by
      rw [mem_implicateSets_iff_forall_mem_hornClosure hh]
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwF
      · rwa [Finset.erase_insert huF]
      · have hwu : w ≠ u := fun hEq ↦ huF (hEq ▸ hwF)
        have herase_eq : (insert u F).erase w = insert u (F.erase w) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hxw, hm⟩ ↦ hm.elim Or.inl fun hxF ↦ Or.inr ⟨hxw, hxF⟩,
            fun hm ↦ hm.elim (fun hxu ↦ ⟨fun hxw ↦ hwu (hxw.symm.trans hxu), Or.inl hxu⟩)
              fun ⟨hxw, hxF⟩ ↦ ⟨hxw, Or.inr hxF⟩⟩
        rw [herase_eq]
        cases hFw : h (F.erase w)
        · have hFw_maj : hypergraphHornMajorant h (F.erase w) = false := by
            by_contra htrue
            have htrue' : hypergraphHornMajorant h (F.erase w) = true := by
              cases hval : hypergraphHornMajorant h (F.erase w) <;> simp_all
            exact Nat.not_lt_of_ge
              (hFmin _ (Finset.mem_filter.mpr ⟨mem_trueFinset_iff.mpr htrue', hFw⟩))
              (Finset.card_lt_card (Finset.erase_ssubset hwF))
          rw [hypergraphHornMajorant_apply, evalHornCNF_circularCNF_eq_false_iff] at hFw_maj
          obtain ⟨J, hJ, hJcard⟩ := hFw_maj
          have hFmaj_true : ∀ E ∈ implicateSets h, (E \ F).card ≠ 1 := by
            rw [mem_trueFinset_iff, hypergraphHornMajorant_apply,
              evalHornCNF_circularCNF_eq_true_iff] at hFmaj
            exact hFmaj
          have hwJ : w ∈ J := by
            by_contra hwJ
            have hsdiff : J \ F.erase w = J \ F := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
              exact ⟨fun ⟨hxJ, hx⟩ ↦ ⟨hxJ, fun hxF ↦ hx ⟨fun hxw ↦ hwJ (hxw ▸ hxJ), hxF⟩⟩,
                fun ⟨hxJ, hxF⟩ ↦ ⟨hxJ, fun ⟨_, hxF'⟩ ↦ hxF hxF'⟩⟩
            exact hFmaj_true J hJ (hsdiff ▸ hJcard)
          obtain ⟨y, hyEq⟩ := Finset.card_eq_one.mp hJcard
          have hyw : y = w := (Finset.mem_singleton.mp
            (hyEq ▸ Finset.mem_sdiff.mpr ⟨hwJ, Finset.notMem_erase w F⟩)).symm
          rw [hyw] at hyEq
          have hJw_sub : J.erase w ⊆ insert u (F.erase w) := fun x hx ↦ by
            obtain ⟨hxw, hxJ⟩ := Finset.mem_erase.mp hx
            by_contra hx_not
            exact hxw (Finset.mem_singleton.mp (hyEq ▸ Finset.mem_sdiff.mpr
              ⟨hxJ, fun hxFw ↦ hx_not (Finset.mem_insert_of_mem hxFw)⟩))
          exact hornClosure_mono h hJw_sub
            ((mem_implicateSets_iff_forall_mem_hornClosure hh).mp hJ w hwJ)
        · exact hu_exch w hwF hFw
    have hdiff_eq : insert u F \ F = {u} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hxu, hxF⟩ ↦ hxu.resolve_right hxF,
        fun hxu ↦ ⟨Or.inl hxu, fun hxF ↦ huF (hxu ▸ hxF)⟩⟩
    rw [mem_trueFinset_iff, hypergraphHornMajorant_apply,
      evalHornCNF_circularCNF_eq_true_iff] at hFmaj
    exact hFmaj (insert u F) hI_imp (by rw [hdiff_eq, Finset.card_singleton])

omit [Fintype V] in
/-- Implicate form of Lemma `\label{t-hH-characterization}`: a definite Horn function `h` is
hypergraph Horn if and only if every false set `F` of `h` admits `u ∉ F` with
`IsHornImplicate h (F, u)` and `IsHornImplicate h (insert u (F.erase v), v)` for every `v ∈ F`
satisfying `h (F.erase v) = true`. -/
theorem isHypergraphHorn_iff_implicate_exchange [Finite V] {h : Finset V → Bool}
    (hh : IsDefiniteHorn h) :
    IsHypergraphHorn h ↔
      ∀ F : Finset V, h F = false →
        ∃ u ∉ F, IsHornImplicate h (F, u) ∧
          ∀ v ∈ F, h (F.erase v) = true → IsHornImplicate h (insert u (F.erase v), v) := by
  have : Fintype V := Fintype.ofFinite V
  rw [isHypergraphHorn_iff_exchange hh]
  refine forall₂_congr fun F _ ↦ exists_congr fun u ↦ ?_
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hu_cl, huF⟩, hexch⟩
    refine ⟨huF, (isHornImplicate_iff_mem_hornClosure_sdiff hh).mpr
      (Finset.mem_sdiff.mpr ⟨hu_cl, huF⟩), fun v hvF hv_true ↦ ?_⟩
    have hvu : v ∉ insert u (F.erase v) := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact huF hvF
      · exact (Finset.mem_erase.mp hmem').1 rfl
    exact (isHornImplicate_iff_mem_hornClosure_sdiff hh).mpr
      (Finset.mem_sdiff.mpr ⟨hexch v hvF hv_true, hvu⟩)
  · rintro ⟨huF, him, hexch⟩
    have hu_cl := (Finset.mem_sdiff.mp
      ((isHornImplicate_iff_mem_hornClosure_sdiff hh).mp him)).1
    exact ⟨⟨hu_cl, huF⟩, fun v hvF hv_true ↦
      (Finset.mem_sdiff.mp
        ((isHornImplicate_iff_mem_hornClosure_sdiff hh).mp (hexch v hvF hv_true))).1⟩

/-! ### 2. Minimal Circular Representations and Standard Generators -/

private lemma sup_mem_implicateSets_of_subset {f : Finset V → Bool} {S : Finset (Finset V)}
    (hS : S ⊆ implicateSets f) : S.sup id ∈ implicateSets f := by
  induction S using Finset.induction_on with
  | empty => simpa using empty_mem_implicateSets f
  | insert I s _ ih =>
    rw [Finset.sup_insert, id_eq]
    exact union_mem_implicateSets (hS (Finset.mem_insert_self I s))
      (ih fun J hJ ↦ hS (Finset.mem_insert_of_mem hJ))

omit [Fintype V] in
/-- Every minimal circular representation `H` of a Boolean function `h` satisfies `∅ ∉ H`. -/
theorem notMem_empty_of_isMinimalCircularRep
    {H : Finset (Finset V)} {h : Finset V → Bool} (hmin : IsMinimalCircularRep H h) :
    ∅ ∉ H := by
  intro h0
  obtain ⟨heval, hproper⟩ := isMinimalCircularRep_iff.mp hmin
  have hcnf : circularCNF (H.erase ∅) = circularCNF H := by
    ext c; simp only [mem_circularCNF_iff, Finset.mem_erase]
    exact ⟨fun ⟨E, ⟨_, hE⟩, v, hv, hc⟩ ↦ ⟨E, hE, v, hv, hc⟩, fun ⟨E, hE, v, hv, hc⟩ ↦
      ⟨E, ⟨fun hE0 ↦ Finset.notMem_empty v (hE0 ▸ hv), hE⟩, v, hv, hc⟩⟩
  exact hproper (H.erase ∅) (Finset.erase_ssubset h0) (by rw [hcnf, heval])

omit [Fintype V] in
private lemma exists_isMinimalCircularRep_subset {G : Finset (Finset V)} {h : Finset V → Bool}
    (hG : evalHornCNF (circularCNF G) = h) :
    ∃ Hmin ⊆ G, IsMinimalCircularRep Hmin h := by
  classical
  let S : Finset (Finset (Finset V)) :=
    G.powerset.filter fun H' ↦ evalHornCNF (circularCNF H') = h
  have hSne : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hG⟩⟩
  obtain ⟨Hmin, hHS, hHmin⟩ := S.exists_min_image Finset.card hSne
  rw [Finset.mem_filter, Finset.mem_powerset] at hHS
  refine ⟨Hmin, hHS.1, isMinimalCircularRep_iff.mpr ⟨hHS.2, fun H' hssub hEq ↦ ?_⟩⟩
  exact Nat.not_lt_of_ge (hHmin H' (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hssub.subset.trans hHS.1), hEq⟩)) (Finset.card_lt_card hssub)

private lemma evalHornCNF_circularCNF_ge_of_subset_implicateSets {h : Finset V → Bool}
    (hh : IsHypergraphHorn h) {G : Finset (Finset V)} (hG : G ⊆ implicateSets h) :
    h ≤ evalHornCNF (circularCNF G) := by
  have hmaj : evalHornCNF (circularCNF (implicateSets h)) = h := by
    rw [← hypergraphHornMajorant_def, isHypergraphHorn_iff_hypergraphHornMajorant_eq.mp hh]
  calc
    h = evalHornCNF (circularCNF (implicateSets h)) := hmaj.symm
    _ ≤ evalHornCNF (circularCNF G) := evalHornCNF_anti (circularCNF_mono hG)

private lemma exists_replace_proper_subset_of_isMinimalCircularRep {H : Finset (Finset V)}
    {h : Finset V → Bool} (hH : H ⊆ implicateSets h) (hmin : IsMinimalCircularRep H h)
    {K : Finset V} (hK : K ∈ H \ standardGenerator h) :
    ∃ M ∈ implicateSets h, M ⊂ K ∧ evalHornCNF (circularCNF (insert M (H.erase K))) = h := by
  obtain ⟨hKH, hKnG⟩ := Finset.mem_sdiff.mp hK
  have hnot := mem_standardGenerator_iff.not.mp hKnG; push Not at hnot
  obtain ⟨S₀, hS₀sub, hS₀sup⟩ := hnot (hH hKH)
  let Fam : Finset (Finset (Finset V)) :=
    ((implicateSets h).erase K).powerset.filter fun S ↦ S.sup id = K
  obtain ⟨J, hJfam, hJmin⟩ := Fam.exists_min_image Finset.card
    ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS₀sub, hS₀sup⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hJfam
  obtain ⟨hJsub, hJsup⟩ := hJfam
  have hJ_ne : J.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact notMem_empty_of_isMinimalCircularRep hmin
      ((by simpa [hemp] using hJsup.symm : K = ∅) ▸ hKH)
  obtain ⟨J₁, hJ₁J⟩ := hJ_ne
  have hJe_ne : (J.erase J₁).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hemp
    rcases hemp with rfl | hJeq
    · exact Finset.notMem_empty J₁ hJ₁J
    · exact (Finset.mem_erase.mp (hJsub hJ₁J)).1 (by simpa [hJeq] using hJsup)
  obtain ⟨J₂, hJ₂mem⟩ := hJe_ne
  obtain ⟨hJ₂ne, hJ₂J⟩ := Finset.mem_erase.mp hJ₂mem
  have hstep : ∀ {Ji : Finset V}, Ji ∈ J →
      (J.erase Ji).sup id ∈ implicateSets h ∧ (J.erase Ji).sup id ⊂ K := by
    intro Ji hJi
    refine ⟨sup_mem_implicateSets_of_subset fun A hA ↦
      (Finset.mem_erase.mp (hJsub (Finset.erase_subset _ _ hA))).2, ?_⟩
    refine (hJsup ▸ Finset.sup_mono (Finset.erase_subset Ji J)).ssubset_of_ne fun hEq ↦ ?_
    have hmem : J.erase Ji ∈ Fam := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset Ji J).trans hJsub), hEq⟩
    exact Nat.not_lt_of_ge (hJmin _ hmem) (Finset.card_lt_card (Finset.erase_ssubset hJi))
  obtain ⟨hH₁imp, hH₁ssub⟩ := hstep hJ₁J
  obtain ⟨hH₂imp, hH₂ssub⟩ := hstep hJ₂J
  set H₁ : Finset V := (J.erase J₁).sup id
  set H₂ : Finset V := (J.erase J₂).sup id
  have hH₁₂ : H₁ ∪ H₂ = K := by
    have hJunion : J.erase J₁ ∪ J.erase J₂ = J := by
      ext A; simp only [Finset.mem_union, Finset.mem_erase]
      refine ⟨fun hA ↦ hA.elim And.right And.right, fun hA ↦ ?_⟩
      by_cases hA1 : A = J₁
      · exact Or.inr ⟨hA1 ▸ hJ₂ne.symm, hA⟩
      · exact Or.inl ⟨hA1, hA⟩
    rw [← hJsup, ← hJunion, Finset.sup_union]
  by_contra hneither; push Not at hneither
  have hh : IsHypergraphHorn h := ⟨H, (isMinimalCircularRep_iff.mp hmin).1.symm⟩
  have hex_false : ∀ {M : Finset V}, M ∈ implicateSets h → M ⊂ K →
      ∃ F : Finset V, h F = false ∧
        evalHornCNF (circularCNF (insert M (H.erase K))) F = true := by
    intro M hMimp hMssub
    have hle := evalHornCNF_circularCNF_ge_of_subset_implicateSets hh
      (Finset.insert_subset_iff.mpr ⟨hMimp, (Finset.erase_subset K H).trans hH⟩)
    by_contra hall; push Not at hall; apply hneither M hMimp hMssub
    ext X; cases hX : h X
    · have hfalse := hall X hX
      cases hG : evalHornCNF (circularCNF (insert M (H.erase K))) X <;> simp_all
    · exact mem_trueFinset_iff.mp
        ((le_iff_trueFinset_subset.mp hle) (mem_trueFinset_iff.mpr hX))
  obtain ⟨F₁, hF₁h, hF₁G⟩ := hex_false hH₁imp hH₁ssub
  obtain ⟨F₂, hF₂h, hF₂G⟩ := hex_false hH₂imp hH₂ssub
  have hHeval : evalHornCNF (circularCNF H) = h := (isMinimalCircularRep_iff.mp hmin).1
  have hF₁H : evalHornCNF (circularCNF H) F₁ = false := hHeval ▸ hF₁h
  have hF₂H : evalHornCNF (circularCNF H) F₂ = false := hHeval ▸ hF₂h
  rw [evalHornCNF_circularCNF_eq_false_iff] at hF₁H hF₂H
  rw [evalHornCNF_circularCNF_eq_true_iff] at hF₁G hF₂G
  obtain ⟨E₁, hE₁H, hE₁card⟩ := hF₁H
  obtain ⟨E₂, hE₂H, hE₂card⟩ := hF₂H
  have hE₁K : E₁ = K := by
    by_contra hneK
    exact hF₁G E₁ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hneK, hE₁H⟩)) hE₁card
  have hE₂K : E₂ = K := by
    by_contra hneK
    exact hF₂G E₂ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hneK, hE₂H⟩)) hE₂card
  rw [hE₁K] at hE₁card; rw [hE₂K] at hE₂card
  obtain ⟨x₁, hx₁Eq⟩ := Finset.card_eq_one.mp hE₁card
  obtain ⟨x₂, hx₂Eq⟩ := Finset.card_eq_one.mp hE₂card
  obtain ⟨hx₁K, hx₁F₁⟩ := Finset.mem_sdiff.mp (hx₁Eq ▸ Finset.mem_singleton_self x₁)
  obtain ⟨hx₂K, hx₂F₂⟩ := Finset.mem_sdiff.mp (hx₂Eq ▸ Finset.mem_singleton_self x₂)
  have hnot_mem : ∀ {M F : Finset V} {x : V}, M ⊂ K → K \ F = {x} →
      (M \ F).card ≠ 1 → x ∉ M := by
    intro M F x hMssub hKF hne1 hxM
    have hdiff : M \ F = {x} := Finset.Subset.antisymm
      (fun y hy ↦ hKF ▸ Finset.sdiff_subset_sdiff hMssub.subset Subset.rfl hy)
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
        ⟨hxM, (Finset.mem_sdiff.mp (hKF ▸ Finset.mem_singleton_self x)).2⟩))
    exact hne1 (by rw [hdiff, Finset.card_singleton])
  have hx₁nH₁ : x₁ ∉ H₁ :=
    hnot_mem hH₁ssub hx₁Eq (hF₁G H₁ (Finset.mem_insert_self _ _))
  have hx₂nH₂ : x₂ ∉ H₂ :=
    hnot_mem hH₂ssub hx₂Eq (hF₂G H₂ (Finset.mem_insert_self _ _))
  have hx₁H₂ : x₁ ∈ H₂ := (Finset.mem_union.mp (hH₁₂ ▸ hx₁K)).resolve_left hx₁nH₁
  have hx₂H₁ : x₂ ∈ H₁ := (Finset.mem_union.mp (hH₁₂ ▸ hx₂K)).resolve_right hx₂nH₂
  have hx₁₂ : x₁ ≠ x₂ := fun hEq ↦ hx₂nH₂ (hEq ▸ hx₁H₂)
  have hF_true : F₁ ∩ F₂ ∈ trueFinset h := by
    rw [mem_trueFinset_iff, ← hHeval, evalHornCNF_circularCNF_eq_true_iff]
    intro E hE
    by_cases hEK : E = K
    · have hKdiff : E \ (F₁ ∩ F₂) = {x₁, x₂} := by
        rw [Finset.sdiff_inter_distrib_right, hEK, hx₁Eq, hx₂Eq]; ext y; simp
      rw [hKdiff, Finset.card_pair hx₁₂]; omega
    · have hc1 := hF₁G E (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEK, hE⟩))
      have hc2 := hF₂G E (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEK, hE⟩))
      intro hcard1
      obtain ⟨y, hyEq⟩ := Finset.card_eq_one.mp hcard1
      have hsub1 : E \ F₁ ⊆ E \ (F₁ ∩ F₂) :=
        Finset.sdiff_subset_sdiff Subset.rfl Finset.inter_subset_left
      rw [hyEq] at hsub1
      have hy_not1 : E \ F₁ = ∅ := (Finset.subset_singleton_iff.mp hsub1).resolve_right
        fun h1 ↦ hc1 (by rw [h1, Finset.card_singleton])
      have hsub2 : E \ F₂ ⊆ E \ (F₁ ∩ F₂) :=
        Finset.sdiff_subset_sdiff Subset.rfl Finset.inter_subset_right
      rw [hyEq] at hsub2
      have hy_not2 : E \ F₂ = ∅ := (Finset.subset_singleton_iff.mp hsub2).resolve_right
        fun h2 ↦ hc2 (by rw [h2, Finset.card_singleton])
      have hemp : E \ (F₁ ∩ F₂) = ∅ := by
        rw [Finset.sdiff_inter_distrib_right, hy_not1, hy_not2, Finset.empty_union]
      rw [hemp, Finset.card_empty] at hcard1; omega
  have hH₁F₁ : H₁ \ F₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
    hx₁nH₁ ((Finset.mem_singleton.mp (hx₁Eq ▸
      Finset.sdiff_subset_sdiff hH₁ssub.subset Subset.rfl hy)) ▸ (Finset.mem_sdiff.mp hy).1)
  have hH₁F₂ : H₁ \ F₂ = {x₂} := Finset.Subset.antisymm
    (fun y hy ↦ hx₂Eq ▸ Finset.sdiff_subset_sdiff hH₁ssub.subset Subset.rfl hy)
    (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hx₂H₁, hx₂F₂⟩))
  have hH₁F : H₁ \ (F₁ ∩ F₂) = {x₂} := by
    rw [Finset.sdiff_inter_distrib_right, hH₁F₁, hH₁F₂, Finset.empty_union]
  exact card_sdiff_ne_one_of_mem_implicateSets hH₁imp hF_true (by rw [hH₁F, Finset.card_singleton])

/-- If `H ⊆ implicateSets h` is a minimal circular representation of `h` and
`K ∈ H \ standardGenerator h`, then `K` can be replaced by a member `K' ∈ standardGenerator h`
such that `insert K' (H.erase K)` still represents `h`. -/
theorem exists_replace_mem_standardGenerator_of_isMinimalCircularRep
    {H : Finset (Finset V)} {h : Finset V → Bool}
    (hH : H ⊆ implicateSets h) (hmin : IsMinimalCircularRep H h)
    {K : Finset V} (hK : K ∈ H \ standardGenerator h) :
    ∃ K' ∈ standardGenerator h, evalHornCNF (circularCNF (insert K' (H.erase K))) = h := by
  have hind : ∀ n : ℕ, ∀ H K, K.card = n → H ⊆ implicateSets h → IsMinimalCircularRep H h →
      K ∈ H \ standardGenerator h →
      ∃ K' ∈ standardGenerator h, evalHornCNF (circularCNF (insert K' (H.erase K))) = h := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro H K hcard hH' hmin' hK'
      obtain ⟨M, hMimp, hMssub, hMeval⟩ :=
        exists_replace_proper_subset_of_isMinimalCircularRep hH' hmin' hK'
      by_cases hMG : M ∈ standardGenerator h
      · exact ⟨M, hMG, hMeval⟩
      · obtain ⟨Hmin, hHmin_sub, hHmin_rep⟩ := exists_isMinimalCircularRep_subset hMeval
        have hMHmin : M ∈ Hmin := by
          by_contra hMn
          have hsub : Hmin ⊆ H.erase K := fun E hE ↦
            (Finset.mem_insert.mp (hHmin_sub hE)).resolve_left fun hEq ↦ hMn (hEq ▸ hE)
          exact (isMinimalCircularRep_iff.mp hmin').2 Hmin
            (hsub.trans_ssubset (Finset.erase_ssubset (Finset.mem_sdiff.mp hK').1))
            (isMinimalCircularRep_iff.mp hHmin_rep).1
        have hHmin_imp : Hmin ⊆ implicateSets h := hHmin_sub.trans
          (Finset.insert_subset_iff.mpr ⟨hMimp, (Finset.erase_subset K H).trans hH'⟩)
        obtain ⟨K', hK'G, hK'eval⟩ := ih M.card (hcard ▸ Finset.card_lt_card hMssub) Hmin M rfl
          hHmin_imp hHmin_rep (Finset.mem_sdiff.mpr ⟨hMHmin, hMG⟩)
        refine ⟨K', hK'G, le_antisymm ?_ ?_⟩
        · have hsub_rep : insert K' (Hmin.erase M) ⊆ insert K' (H.erase K) := by
            refine Finset.insert_subset_insert K' fun E hE ↦ ?_
            obtain ⟨hEM, hEHmin⟩ := Finset.mem_erase.mp hE
            exact (Finset.mem_insert.mp (hHmin_sub hEHmin)).resolve_left hEM
          exact hK'eval ▸ evalHornCNF_anti (circularCNF_mono hsub_rep)
        · exact evalHornCNF_circularCNF_ge_of_subset_implicateSets
            ⟨H, (isMinimalCircularRep_iff.mp hmin').1.symm⟩
            (Finset.insert_subset_iff.mpr
              ⟨(isUnionGenerator_standardGenerator h).1 hK'G, (Finset.erase_subset K H).trans hH'⟩)
  exact hind K.card H K rfl hH hmin hK

/-- Every hypergraph Horn function `h` admits a minimal circular representation `H` contained in
`standardGenerator h`. -/
theorem exists_minimalCircularRep_subset_standardGenerator {h : Finset V → Bool}
    (hh : IsHypergraphHorn h) :
    ∃ H : Finset (Finset V), IsMinimalCircularRep H h ∧ H ⊆ standardGenerator h := by
  classical
  let S : Finset (Finset (Finset V)) :=
    Finset.univ.filter fun H ↦ H ⊆ implicateSets h ∧ IsMinimalCircularRep H h
  have hmaj : evalHornCNF (circularCNF (implicateSets h)) = h := by
    rw [← hypergraphHornMajorant_def, isHypergraphHorn_iff_hypergraphHornMajorant_eq.mp hh]
  obtain ⟨H₀, hH₀sub, hH₀min⟩ := exists_isMinimalCircularRep_subset hmaj
  obtain ⟨H, hHS, hHmin⟩ := S.exists_min_image (fun H ↦ (H \ standardGenerator h).card)
    ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH₀sub, hH₀min⟩⟩
  obtain ⟨-, hHimp, hHrep⟩ := Finset.mem_filter.mp hHS
  by_cases hsub : H ⊆ standardGenerator h
  · exact ⟨H, hHrep, hsub⟩
  · obtain ⟨K, hKH, hKnG⟩ := Finset.not_subset.mp hsub
    obtain ⟨K', hK'G, hK'eval⟩ :=
      exists_replace_mem_standardGenerator_of_isMinimalCircularRep hHimp hHrep
        (Finset.mem_sdiff.mpr ⟨hKH, hKnG⟩)
    obtain ⟨H', hH'sub, hH'rep⟩ := exists_isMinimalCircularRep_subset hK'eval
    have hH'imp : H' ⊆ implicateSets h := hH'sub.trans
      (Finset.insert_subset_iff.mpr
        ⟨(isUnionGenerator_standardGenerator h).1 hK'G, (Finset.erase_subset K H).trans hHimp⟩)
    have hdiff_sub : H' \ standardGenerator h ⊆ (H \ standardGenerator h).erase K := by
      intro E hE
      obtain ⟨hEH', hEnG⟩ := Finset.mem_sdiff.mp hE
      rcases Finset.mem_insert.mp (hH'sub hEH') with rfl | hEer
      · exact absurd hK'G hEnG
      · obtain ⟨hEK, hEH⟩ := Finset.mem_erase.mp hEer
        exact Finset.mem_erase.mpr ⟨hEK, Finset.mem_sdiff.mpr ⟨hEH, hEnG⟩⟩
    exact absurd ((Finset.card_le_card hdiff_sub).trans_lt
      (Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_sdiff.mpr ⟨hKH, hKnG⟩))))
      (Nat.not_lt_of_ge (hHmin H' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'imp, hH'rep⟩)))

/-- Every hypergraph Horn function `h` is represented by the circular CNF of its standard
generator `standardGenerator h`. -/
theorem evalHornCNF_circularCNF_standardGenerator_eq {h : Finset V → Bool}
    (hh : IsHypergraphHorn h) :
    evalHornCNF (circularCNF (standardGenerator h)) = h := by
  obtain ⟨H, hHrep, hHsub⟩ := exists_minimalCircularRep_subset_standardGenerator hh
  exact le_antisymm
    ((evalHornCNF_anti (circularCNF_mono hHsub)).trans_eq (isMinimalCircularRep_iff.mp hHrep).1)
    (evalHornCNF_circularCNF_ge_of_subset_implicateSets hh (isUnionGenerator_standardGenerator h).1)

/-! ### 3. Implicate Duality Involutivity and Main TFAE -/

/-- For every Boolean function `f`, applying `implicateDual` twice recovers
`hypergraphHornMajorant f`. -/
theorem implicateDual_implicateDual_eq_hypergraphHornMajorant (f : Finset V → Bool) :
    implicateDual (implicateDual f) = hypergraphHornMajorant f := by
  rw [← trueFinset_inj, trueFinset_implicateDual]
  ext T
  rw [mem_complFamily_iff, mem_trueFinset_iff_of_isHypergraphHorn
      (isHypergraphHorn_hypergraphHornMajorant f),
    implicateSets_hypergraphHornMajorant, mem_implicateSets_iff_forall_true_card_sdiff_ne_one]
  have hsdiff : ∀ A B : Finset V, A \ B = Bᶜ \ Aᶜ := fun A B ↦ by
    ext x; simp [Finset.mem_sdiff, Finset.mem_compl, and_comm]
  constructor
  · intro hall J hJ
    rw [hsdiff J T]
    exact hall Jᶜ (by rw [trueFinset_implicateDual, mem_complFamily_iff, compl_compl]; exact hJ)
  · intro hall S hS
    rw [trueFinset_implicateDual, mem_complFamily_iff] at hS
    simpa [hsdiff Tᶜ S] using hall Sᶜ hS

/-- For any hypergraph Horn function `h`, `implicateDual (implicateDual h) = h`. -/
theorem implicateDual_implicateDual_of_isHypergraphHorn {h : Finset V → Bool}
    (hh : IsHypergraphHorn h) :
    implicateDual (implicateDual h) = h := by
  rw [implicateDual_implicateDual_eq_hypergraphHornMajorant,
    isHypergraphHorn_iff_hypergraphHornMajorant_eq.mp hh]

/-- **Five-way characterization of hypergraph Horn functions (arbitrary `f`)**: for any Boolean
function `f : Finset V → Bool`, being hypergraph Horn, coinciding with `hypergraphHornMajorant f`,
coinciding with `implicateDual (implicateDual f)`, and the `(I \ F).card = 1` false-set properties
over `implicateSets f` and `standardGenerator f` are pairwise equivalent. -/
theorem hypergraphHorn_five_tfae (f : Finset V → Bool) :
    List.TFAE
      [ IsHypergraphHorn f
      , hypergraphHornMajorant f = f
      , implicateDual (implicateDual f) = f
      , ∀ F : Finset V, f F = false → ∃ I ∈ implicateSets f, (I \ F).card = 1
      , ∀ F : Finset V, f F = false → ∃ I ∈ standardGenerator f, (I \ F).card = 1
      ] := by
  tfae_have 1 → 2 := isHypergraphHorn_iff_hypergraphHornMajorant_eq.mp
  tfae_have 2 → 3 := fun hEq ↦ by
    rw [implicateDual_implicateDual_eq_hypergraphHornMajorant, hEq]
  tfae_have 3 → 1 := fun hEq ↦ hEq ▸ isHypergraphHorn_implicateDual (implicateDual f)
  tfae_have 2 ↔ 4 := hypergraphHornMajorant_eq_iff_forall_false
  tfae_have 1 → 5 := fun hf F hF ↦ by
    rw [← evalHornCNF_circularCNF_standardGenerator_eq hf,
      evalHornCNF_circularCNF_eq_false_iff] at hF
    exact hF
  tfae_have 5 → 4 := fun hgen F hF ↦ by
    obtain ⟨I, hI, hcard⟩ := hgen F hF
    exact ⟨I, (isUnionGenerator_standardGenerator f).1 hI, hcard⟩
  tfae_finish

/-- **Main six-way characterization of hypergraph Horn functions**: for any definite Horn function
`f : Finset V → Bool`, the five characterizations of `hypergraphHorn_five_tfae` are equivalent to
the generalized Mac Lane–Steinitz exchange property. -/
theorem hypergraphHorn_tfae {f : Finset V → Bool} (hf : IsDefiniteHorn f) :
    List.TFAE
      [ IsHypergraphHorn f
      , hypergraphHornMajorant f = f
      , implicateDual (implicateDual f) = f
      , ∀ F : Finset V, f F = false → ∃ I ∈ implicateSets f, (I \ F).card = 1
      , ∀ F : Finset V, f F = false → ∃ I ∈ standardGenerator f, (I \ F).card = 1
      , ∀ F : Finset V, f F = false →
          ∃ u ∈ hornClosure f F \ F,
            ∀ v ∈ F, f (F.erase v) = true → v ∈ hornClosure f (insert u (F.erase v))
      ] := by
  have h5 := hypergraphHorn_five_tfae f
  tfae_have 1 ↔ 2 := h5.out 1 2
  tfae_have 1 ↔ 3 := h5.out 1 3
  tfae_have 1 ↔ 4 := h5.out 1 4
  tfae_have 1 ↔ 5 := h5.out 1 5
  tfae_have 1 ↔ 6 := isHypergraphHorn_iff_exchange hf
  tfae_finish

/-- Implicate-duality `implicateDual` restricts to a bijection (in fact an involution) on the set
of hypergraph Horn functions. -/
theorem bijOn_implicateDual_isHypergraphHorn :
    Set.BijOn (implicateDual (V := V)) {h | IsHypergraphHorn h} {h | IsHypergraphHorn h} := by
  refine ⟨fun h _ ↦ isHypergraphHorn_implicateDual h, fun h₁ hh₁ h₂ hh₂ hEq ↦ ?_,
    fun h hh ↦ ⟨implicateDual h, isHypergraphHorn_implicateDual h,
      implicateDual_implicateDual_of_isHypergraphHorn hh⟩⟩
  calc
    h₁ = implicateDual (implicateDual h₁) :=
      (implicateDual_implicateDual_of_isHypergraphHorn hh₁).symm
    _ = implicateDual (implicateDual h₂) := congrArg implicateDual hEq
    _ = h₂ := implicateDual_implicateDual_of_isHypergraphHorn hh₂

/-- Every hypergraph Horn function `h` arises as the implicate dual `implicateDual g` of a
hypergraph Horn function `g` (namely `g = implicateDual h`). -/
theorem exists_implicateDual_eq_of_isHypergraphHorn (h : Finset V → Bool)
    (hh : IsHypergraphHorn h) :
    ∃ g : Finset V → Bool, IsHypergraphHorn g ∧ implicateDual g = h :=
  ⟨implicateDual h, isHypergraphHorn_implicateDual h,
    implicateDual_implicateDual_of_isHypergraphHorn hh⟩

end Characterizations

/-! ### 4. Equivalence with Matroid Circuit Axioms -/

section MatroidEquivalence

variable {V : Type*} [Finite V] [DecidableEq V]

/-- A finite set family `C` satisfies the matroid circuit axioms (without requiring `C.Nonempty`,
allowing the free matroid) if and only if `C` is the family of finite circuits of a Mathlib
`Matroid V` on ground set `Set.univ`. -/
theorem isMatroidCircuitFamily_iff_exists_matroid {C : Finset (Finset V)} :
    IsMatroidCircuitFamily C ↔
      ∃ M : Matroid V, M.E = Set.univ ∧ ∀ X : Finset V, M.IsCircuit (X : Set V) ↔ X ∈ C := by
  constructor
  · rintro ⟨h0, hanti, helim⟩
    let 𝒞 : Set (Set V) := (↑) '' (C : Set (Finset V))
    refine ⟨Matroid.ofCircuitsOfFinite Set.univ 𝒞 Set.finite_univ
      (fun _ _ ↦ Set.subset_univ _)
      (by rintro ⟨X, hXC, hX0⟩; exact h0 ((Finset.coe_eq_empty.mp hX0) ▸ hXC))
      (by rintro _ ⟨X₁, hX₁, rfl⟩ _ ⟨X₂, hX₂, rfl⟩ hsub
          exact congrArg (fun X : Finset V ↦ (X : Set V))
            (hanti.eq hX₁ hX₂ (Finset.coe_subset.mp hsub)))
      (by rintro _ ⟨X₁, hX₁, rfl⟩ _ ⟨X₂, hX₂, rfl⟩ hne e ⟨he₁, he₂⟩
          obtain ⟨X₃, hX₃, hX₃sub⟩ := helim X₁ hX₁ X₂ hX₂
            (fun hEq ↦ hne (congrArg (fun X : Finset V ↦ (X : Set V)) hEq)) e
            (Finset.mem_inter.mpr ⟨Finset.mem_coe.mp he₁, Finset.mem_coe.mp he₂⟩)
          refine ⟨(X₃ : Set V), ⟨X₃, hX₃, rfl⟩, ?_⟩
          rw [← Finset.coe_union, ← Finset.coe_erase]
          exact Finset.coe_subset.mpr hX₃sub), rfl, fun X ↦ ?_⟩
    rw [Matroid.ofCircuitsOfFinite_isCircuit_iff]
    exact ⟨fun ⟨Y, hYC, hYX⟩ ↦ (Finset.coe_inj.mp hYX) ▸ hYC, fun hXC ↦ ⟨X, hXC, rfl⟩⟩
  · rintro ⟨M, -, hcirc⟩
    refine ⟨fun h0 ↦ M.empty_not_isCircuit (by simpa using (hcirc ∅).mpr h0), ?_, ?_⟩
    · intro C₁ hC₁ C₂ hC₂ hne hsub
      exact hne (Finset.coe_inj.mp (((hcirc C₁).mpr hC₁).eq_of_subset_isCircuit
        ((hcirc C₂).mpr hC₂) (Finset.coe_subset.mpr hsub)))
    · intro C₁ hC₁ C₂ hC₂ hne u _
      obtain ⟨S₃, hS₃sub, hS₃circ⟩ := ((hcirc C₁).mpr hC₁).elimination ((hcirc C₂).mpr hC₂)
        (fun hEq ↦ hne (Finset.coe_inj.mp hEq)) u
      let C₃ : Finset V := (Set.toFinite S₃).toFinset
      have hC₃_coe : (C₃ : Set V) = S₃ := Set.Finite.coe_toFinset _
      refine ⟨C₃, (hcirc C₃).mp (hC₃_coe.symm ▸ hS₃circ), ?_⟩
      rw [← Finset.coe_subset, hC₃_coe, Finset.coe_erase, Finset.coe_union]
      exact hS₃sub

/-- A finite set family `C` satisfies the matroid circuit axioms `\eqref{CC}` (including
nonemptiness) if and only if `C` is the family of finite circuits of a Mathlib `Matroid V` on
ground set `Set.univ` having at least one circuit. -/
theorem circuitAxiomC_iff_exists_nonempty_matroid {C : Finset (Finset V)} :
    CircuitAxiomC C ↔
      ∃ M : Matroid V, M.E = Set.univ ∧ (∃ X : Finset V, M.IsCircuit (X : Set V)) ∧
        ∀ X : Finset V, M.IsCircuit (X : Set V) ↔ X ∈ C := by
  rw [circuitAxiomC_iff, ← isMatroidCircuitFamily_iff, isMatroidCircuitFamily_iff_exists_matroid]
  exact ⟨fun ⟨⟨X, hXC⟩, M, hE, hcirc⟩ ↦ ⟨M, hE, ⟨X, (hcirc X).mpr hXC⟩, hcirc⟩,
    fun ⟨M, hE, ⟨X, hXM⟩, hcirc⟩ ↦ ⟨⟨X, (hcirc X).mp hXM⟩, M, hE, hcirc⟩⟩

end MatroidEquivalence

end Papers.arxiv_2301_05461
