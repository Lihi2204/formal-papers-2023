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

public import PaperLib.Computability.Complexity.PolynomialDelay
public import Papers.arxiv_2301_05461.CoreComputation

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Hypergraph Horn Functions: Implicate-Set Extension and Enumeration

Formalizes the implicate-set extension characterization and polynomial-time decision algorithm
(`\label{t-Q3-solution}`) together with polynomial-delay enumeration of all implicate sets of a
Horn CNF via lexicographic flashlight search (`\label{t-Q2-solution}`) from Section 5.4 of
*Hypergraph Horn Functions* (`hypergraph_horn.tex`,
`arXiv:2301.05461v1`), placed strictly inside `Papers.arxiv_2301_05461`.

## Main declarations

- **Implicate-set extension (`\label{t-Q3-solution}`)**:
  `exists_implicateSet_subset_compl_iff`, `not_t_Q3_solution_literal_typo_fin_two`,
  `inP_implicateSetExtLanguage`, `inP_implicateSetExtLanguage_definite`,
  `exists_implicateSetExtLanguage_witness`.
- **Polynomial-delay implicate-set enumeration (`\label{t-Q2-solution}`)**:
  `polyDelayEnumerable_implicateSets_hornCNF`, `polyDelayEnumerable_implicateSets_definiteHornCNF`,
  `exists_implicateSets_hornCNF_witness`.

## Source correspondence

- `hypergraph_horn.tex`:
  - Lemma `\label{t-Q3-solution}` (ll.808–813):
    `exists_implicateSet_subset_compl_iff`, `inP_implicateSetExtLanguage`,
    `inP_implicateSetExtLanguage_definite`.
  - Theorem `\label{t-Q2-solution}` (ll.817–822):
    `polyDelayEnumerable_implicateSets_hornCNF`,
    `polyDelayEnumerable_implicateSets_definiteHornCNF`.

## Notes

- **Minor source typo (`\label{t-Q3-solution}`, l.809)**: the source writes "$X \subseteq Y$ and
  $I \cap Y = \emptyset$" instead of "$X \subseteq I$ and $I \cap Y = \emptyset$" (cf. l.806 and
  the proof on l.812). `not_t_Q3_solution_literal_typo_fin_two` refutes the literal `X ⊆ Y`
  statement on `Fin 2`.
-/

@[expose] public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Computability Finset

/-! ### 1. Combinatorial Characterization of `Implicate Set Extension` (`t-Q3-solution`) -/

section ImplicateExtensionCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Implicate-set extension characterization (`t-Q3-solution`)**: for any Horn CNF `Ψ` and
subsets `X Y : Finset V`, there exists an implicate set `I ∈ implicateSets (evalHornCNF Ψ)`
satisfying `X ⊆ I` and `Disjoint I Y` if and only if
`X ⊆ implicateCoreFun (evalHornCNF Ψ) Yᶜ`. -/
theorem exists_implicateSet_subset_compl_iff (Ψ : Finset (Finset V × V)) (X Y : Finset V) :
    (∃ I ∈ implicateSets (evalHornCNF Ψ), X ⊆ I ∧ Disjoint I Y) ↔
      X ⊆ implicateCoreFun (evalHornCNF Ψ) Yᶜ := by
  constructor
  · rintro ⟨I, hI, hXI, hIY⟩
    exact hXI.trans (subset_implicateCoreFun_of_mem_implicateSets hI
      (Finset.subset_compl_iff_disjoint_right.mpr hIY))
  · intro hX
    exact ⟨implicateCoreFun (evalHornCNF Ψ) Yᶜ,
      implicateCoreFun_mem_implicateSets (evalHornCNF Ψ) Yᶜ, hX,
      Finset.subset_compl_iff_disjoint_right.mp
        (implicateCoreFun_subset (evalHornCNF Ψ) Yᶜ)⟩

/-- Refutation of the literal typographical variant of `\label{t-Q3-solution}`
(`hypergraph_horn.tex`, l.809), which writes `X ⊆ Y` instead of `X ⊆ I`: on `Fin 2` with
`Ψ = {(∅, 0)}`, `X = {0}`, and `Y = {1}`, `Ψ` is definite Horn and `Disjoint X Y`, while
`X ⊆ algCore Ψ Yᶜ` is true (`algCore Ψ Yᶜ = {0}`) and `X ⊆ Y` is false. -/
theorem not_t_Q3_solution_literal_typo_fin_two :
    ¬ (∀ (Ψ : Finset (Finset (Fin 2) × Fin 2)) (X Y : Finset (Fin 2)),
      IsDefiniteHornCNF Ψ → Disjoint X Y →
        ((∃ I ∈ implicateSets (evalHornCNF Ψ), X ⊆ Y ∧ Disjoint I Y) ↔
          X ⊆ algCore Ψ Yᶜ)) := by
  intro h
  let Ψ : Finset (Finset (Fin 2) × Fin 2) := {(∅, 0)}
  have hdef : IsDefiniteHornCNF Ψ := by
    rw [isDefiniteHornCNF_iff]
    intro c hc
    rw [Finset.mem_singleton] at hc
    subst hc
    exact Finset.notMem_empty 0
  have hdisj : Disjoint ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) := by decide
  have h0imp : ({0} : Finset (Fin 2)) ∈ implicateSets (evalHornCNF Ψ) := by
    rw [mem_implicateSets_iff_forall_true_card_sdiff_ne_one]
    intro S hS
    rw [mem_trueFinset_iff, evalHornCNF_eq_true_iff] at hS
    have h0S : (0 : Fin 2) ∈ S :=
      hS (∅, 0) (Finset.mem_singleton_self _) (Finset.empty_subset S)
    have hsdiff : ({0} : Finset (Fin 2)) \ S = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr h0S)
    simp [hsdiff]
  have hsub_core : ({0} : Finset (Fin 2)) ⊆ algCore Ψ ({1}ᶜ : Finset (Fin 2)) :=
    subset_algCore_of_mem_implicateSets h0imp (by decide)
  obtain ⟨I, -, hXY, -⟩ := (h Ψ {0} {1} hdef hdisj).mpr hsub_core
  exact absurd (hXY (Finset.mem_singleton_self 0)) (by decide)

end ImplicateExtensionCharacterization

/-! ### 2. Polynomial-Time `Implicate Set Extension` (`t-Q3-solution`) -/

section ImplicateSetExt

private def privDecideImplicateSetExt (q : ImplicateExtQuery) : Bool :=
  q.cnf.isDefiniteBool &&
    bvDisjoint (bitVec q.cnf.numVars q.req) (bitVec q.cnf.numVars q.forb) &&
    bvSubset (bitVec q.cnf.numVars q.req)
      (algCoreVec q.cnf (bvCompl (bitVec q.cnf.numVars q.forb)))

private lemma privDecideImplicateSetExt_eq_true_iff (q : ImplicateExtQuery) :
    privDecideImplicateSetExt q = true ↔ q ∈ implicateSetExtLanguage := by
  rw [privDecideImplicateSetExt, Bool.and_eq_true, Bool.and_eq_true,
    FinHornCNF.isDefiniteBool_eq_true_iff, bvDisjoint_bitVec, bvCompl_bitVec, algCoreVec_bitVec,
    bvSubset_bitVec, decide_eq_true_eq, decide_eq_true_eq, and_assoc,
    mem_implicateSetExtLanguage_iff]
  rw [algCore_eq_implicateCoreFun, ← exists_implicateSet_subset_compl_iff]

private lemma computableInPolyTime_privDecideImplicateSetExt :
    ComputableInPolyTime encodeImplicateExtQuery encodeBool privDecideImplicateSetExt := by
  have hdef :=
    computableInPolyTime_implicateExtQuery_cnf.comp computableInPolyTime_cnfIsDefiniteBool
  have hreq := computableInPolyTime_implicateExtQuery_reqVec
  have hforb := computableInPolyTime_implicateExtQuery_forbVec
  have hdisj := (hreq.prodMk hforb).comp computableInPolyTime_bvDisjoint
  have hcore := (computableInPolyTime_implicateExtQuery_cnf.prodMk
    (hforb.comp computableInPolyTime_bvCompl)).comp computableInPolyTime_algCoreVec
  have hsub := (hreq.prodMk hcore).comp computableInPolyTime_bvSubset
  exact ((hdef.and hdisj).and hsub).of_eq fun _ ↦ rfl

/-- **`Implicate Set Extension` is in $\mathrm{P}$ (`t-Q3-solution`)**. -/
theorem inP_implicateSetExtLanguage :
    InP encodeImplicateExtQuery implicateSetExtLanguage :=
  inP_iff.mpr ⟨privDecideImplicateSetExt,
    fun q ↦ (privDecideImplicateSetExt_eq_true_iff q).symm,
    computableInPolyTime_privDecideImplicateSetExt⟩

/-- **`Implicate Set Extension` restricted to definite disjoint triples is in $\mathrm{P}$
(`t-Q3-solution`)**. -/
theorem inP_implicateSetExtLanguage_definite :
    InP (encodeImplicateExtQuery ∘ Subtype.val)
      {q : {q : ImplicateExtQuery // IsDefiniteHornCNF q.cnf.toFinset ∧ Disjoint q.req q.forb} |
        ∃ I ∈ implicateSets (evalHornCNF q.1.cnf.toFinset), q.1.req ⊆ I ∧ Disjoint I q.1.forb} := by
  rcases inP_iff.mp inP_implicateSetExtLanguage with ⟨d, hd_iff, hd_poly⟩
  rcases computableInPolyTime_iff.mp hd_poly with ⟨M⟩
  refine inP_iff.mpr ⟨fun q ↦ d q.1, fun q ↦ ?_,
    computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun q ↦ M.outputsFun q.1 }⟩⟩
  rw [← hd_iff q.1, Set.mem_ofPred_eq, mem_implicateSetExtLanguage_iff]
  exact ⟨fun h ↦ ⟨q.2.1, q.2.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- Non-vacuity witness for `implicateSetExtLanguage`: there exist definite disjoint queries `q₁`
(with nonempty required and forbidden sets) in `implicateSetExtLanguage` and `q₂` outside it. -/
theorem exists_implicateSetExtLanguage_witness :
    ∃ q₁ q₂ : ImplicateExtQuery,
      q₁.cnf.isDefiniteBool = true ∧ Disjoint q₁.req q₁.forb ∧
        q₁.req.Nonempty ∧ q₁.forb.Nonempty ∧ q₁ ∈ implicateSetExtLanguage ∧
      q₂.cnf.isDefiniteBool = true ∧ Disjoint q₂.req q₂.forb ∧
        q₂.req.Nonempty ∧ q₂.forb.Nonempty ∧ q₂ ∉ implicateSetExtLanguage := by
  let Φ : FinHornCNF := ⟨3, [({0}, 1), ({1}, 0)]⟩
  have hΦeq : Φ.toFinset = circularCNF ({{0, 1}} : Finset (Finset (Fin 3))) := by decide
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ implicateSets (evalHornCNF Φ.toFinset) := by
    rw [hΦeq]
    exact subset_implicateSets_circularCNF _ (Finset.mem_singleton_self _)
  refine ⟨⟨Φ, {0}, {2}⟩, ⟨Φ, {0}, {1}⟩, rfl, by decide, ⟨0, by decide⟩, ⟨2, by decide⟩,
    ?_, rfl, by decide, ⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
  · rw [mem_implicateSetExtLanguage_iff]
    exact ⟨FinHornCNF.isDefiniteBool_eq_true_iff.mp rfl, by decide,
      {0, 1}, h01, by decide, by decide⟩
  · rw [mem_implicateSetExtLanguage_iff]
    rintro ⟨-, -, I, hI, hreq, hdisj⟩
    have h0I : (0 : Fin 3) ∈ I := hreq (Finset.mem_singleton_self 0)
    have h1I : (1 : Fin 3) ∉ I := Finset.disjoint_right.mp hdisj (Finset.mem_singleton_self 1)
    have hT : ({2} : Finset (Fin 3)) ∈ trueFinset (evalHornCNF Φ.toFinset) := by
      rw [mem_trueFinset_iff]; decide
    have hsub : I.erase 0 ⊆ ({2} : Finset (Fin 3)) := fun x hx ↦ by
      obtain ⟨hx0, hxI⟩ := Finset.mem_erase.mp hx
      fin_cases x
      · exact absurd rfl hx0
      · exact absurd hxI h1I
      · exact Finset.mem_singleton_self 2
    have h0_in : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) :=
      (isHornImplicate_iff.mp ((mem_implicateSets_iff.mp hI) 0 h0I)).2 {2} hT hsub
    exact absurd h0_in (by decide)

end ImplicateSetExt

/-! ### 3. Polynomial-Delay Enumeration of Implicate Sets (`t-Q2-solution`) -/

section ImplicateSetEnum

private def implicatePrefixExtDec (p : FinHornCNF × List Bool) : Bool :=
  let pad := bvEmpty (p.1.numVars - p.2.length)
  bvSubset (p.2 ++ pad) (algCoreVec p.1 (bvCompl (bvCompl p.2 ++ pad)))

private lemma computableInPolyTime_implicatePrefixExtDec :
    ComputableInPolyTime (encodeProdList encodeFinHornCNF (id : List Bool → List Bool))
      encodeBool implicatePrefixExtDec := by
  have hΦ := computableInPolyTime_fst encodeFinHornCNF (id : List Bool → List Bool)
  have hp := computableInPolyTime_snd encodeFinHornCNF (id : List Bool → List Bool)
  have hn := hΦ.comp computableInPolyTime_cnfNumVars
  have hlen := hp.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hpad := ((hn.prodMk hlen).comp computableInPolyTime_sub_unary).comp
    computableInPolyTime_bvEmpty
  have hreq := (hp.prodMk hpad).comp computableInPolyTime_list_append
  have hforb := ((hp.comp computableInPolyTime_bvCompl).prodMk hpad).comp
    computableInPolyTime_list_append
  have hcore := (hΦ.prodMk (hforb.comp computableInPolyTime_bvCompl)).comp
    computableInPolyTime_algCoreVec
  exact ((hreq.prodMk hcore).comp computableInPolyTime_bvSubset).of_eq fun _ ↦ rfl

private lemma append_bvEmpty_eq_bitVec_ofBitVec {n : ℕ} {bs : List Bool} (hbs : bs.length ≤ n) :
    bs ++ bvEmpty (n - bs.length) = bitVec n (ofBitVec n bs) := by
  refine List.ext_getElem (by simp; omega) fun k hk _ ↦ ?_
  rw [List.length_append, length_bvEmpty] at hk
  have hkn : k < n := by omega
  simp only [bitVec_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk, mem_ofBitVec_iff]
  by_cases hkp : k < bs.length
  · rw [List.getElem_append_left hkp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkp]
    simp
  · have hge : bs.length ≤ k := Nat.le_of_not_lt hkp
    rw [List.getElem_append_right hge]
    simp only [bvEmpty_def, List.getElem_replicate]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

private lemma prefix_bitVec_iff {n : ℕ} {p : List Bool} (hp : p.length ≤ n) (I : Finset (Fin n)) :
    p <+: bitVec n I ↔ ofBitVec n p ⊆ I ∧ Disjoint I (ofBitVec n (bvCompl p)) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun v hv ↦ ?_, Finset.disjoint_left.mpr fun v hvI hvY ↦ ?_⟩
    · rw [mem_ofBitVec_iff] at hv
      have hv_lt : v.1 < p.length := by
        by_contra hge
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv
      have hget : (bitVec n I).getD v.1 false = true := by
        rw [← ht, List.getD_eq_getElem?_getD, List.getElem?_append_left hv_lt,
          ← List.getD_eq_getElem?_getD]
        exact hv
      rwa [getD_bitVec_fin I v, decide_eq_true_eq] at hget
    · rw [mem_ofBitVec_iff, bvCompl_def] at hvY
      have hv_lt : v.1 < p.length := by
        by_contra hge
        have hlen : (p.map Bool.not).length ≤ v.1 := by simpa using Nat.le_of_not_lt hge
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen] at hvY
      have hpf : p[v.1] = false := by
        have hv_lt' : v.1 < (p.map Bool.not).length := by simpa using hv_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_lt', List.getElem_map,
          Option.getD_some, Bool.not_eq_true'] at hvY
        exact hvY
      have hget : (bitVec n I).getD v.1 false = true := by
        rw [getD_bitVec_fin I v, decide_eq_true_eq]; exact hvI
      rw [← ht, List.getD_eq_getElem?_getD, List.getElem?_append_left hv_lt,
        ← List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_lt]
        at hget
      simp [hpf] at hget
  · rintro ⟨hsub, hdisj⟩
    have htake : (bitVec n I).take p.length = p := by
      refine List.ext_getElem (by simp [hp]) fun k hk _ ↦ ?_
      have hkp : k < p.length := by simpa [hp] using hk
      have hkn : k < n := hkp.trans_le hp
      simp only [List.getElem_take, bitVec_def, List.getElem_map, List.getElem_finRange,
        Fin.cast_mk]
      cases hpk : p[k]
      · have hvY : (⟨k, hkn⟩ : Fin n) ∈ ofBitVec n (bvCompl p) := by
          rw [mem_ofBitVec_iff, bvCompl_def]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hkp), hpk]
        have hvI : (⟨k, hkn⟩ : Fin n) ∉ I := Finset.disjoint_right.mp hdisj hvY
        simp [hvI]
      · have hvX : (⟨k, hkn⟩ : Fin n) ∈ ofBitVec n p := by
          rw [mem_ofBitVec_iff]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkp, hpk]
        simp [hsub hvX]
    exact htake ▸ List.take_prefix p.length (bitVec n I)

/-- **Polynomial-delay enumeration of implicate sets (unconditional on `FinHornCNF`,
`t-Q2-solution`)**: for every Horn CNF `Φ : FinHornCNF`, the bitvector representations of
`implicateSets (evalHornCNF Φ.toFinset)` are enumerable with polynomial delay. -/
theorem polyDelayEnumerable_implicateSets_hornCNF :
    PolyDelayEnumerable encodeFinHornCNF
      (fun Φ ↦ (implicateSets (evalHornCNF Φ.toFinset)).image (bitVec Φ.numVars)) := by
  refine polyDelayEnumerable_of_prefixExtension computableInPolyTime_cnfNumVars
    computableInPolyTime_implicatePrefixExtDec ?_ ?_
  · intro Φ w hw
    obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hw
    exact length_bitVec Φ.numVars I
  · intro Φ p hp
    have hcp : (bvCompl p).length ≤ Φ.numVars := by simpa [length_bvCompl] using hp
    have hforb := append_bvEmpty_eq_bitVec_ofBitVec hcp
    rw [length_bvCompl] at hforb
    dsimp only [implicatePrefixExtDec]
    rw [append_bvEmpty_eq_bitVec_ofBitVec hp, hforb, bvCompl_bitVec, algCoreVec_bitVec,
      bvSubset_bitVec, decide_eq_true_eq, algCore_eq_implicateCoreFun,
      ← exists_implicateSet_subset_compl_iff]
    constructor
    · rintro ⟨I, hI, hXI, hIY⟩
      exact ⟨bitVec Φ.numVars I, Finset.mem_image_of_mem _ hI,
        (prefix_bitVec_iff hp I).mpr ⟨hXI, hIY⟩⟩
    · rintro ⟨w, hw, hpw⟩
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨I, hI, (prefix_bitVec_iff hp I).mp hpw⟩

/-- **Polynomial-delay enumeration of implicate sets for definite Horn CNFs (`t-Q2-solution`)**. -/
theorem polyDelayEnumerable_implicateSets_definiteHornCNF :
    PolyDelayEnumerable (encodeFinHornCNF ∘ Subtype.val)
      (fun Φ : {Φ : FinHornCNF // IsDefiniteHornCNF Φ.toFinset} ↦
        (implicateSets (evalHornCNF Φ.1.toFinset)).image (bitVec Φ.1.numVars)) := by
  rcases polyDelayEnumerable_iff.mp polyDelayEnumerable_implicateSets_hornCNF with
    ⟨start, next, S, K, hstart, hnext, hspec⟩
  rcases computableInPolyTime_iff.mp hstart with ⟨Mstart⟩
  rcases computableInPolyTime_iff.mp hnext with ⟨Mnext⟩
  let start' : {Φ : FinHornCNF // IsDefiniteHornCNF Φ.toFinset} → List Bool := fun Φ ↦ start Φ.1
  let next' :
      {Φ : FinHornCNF // IsDefiniteHornCNF Φ.toFinset} × List Bool →
        Bool × List Bool × List Bool :=
    fun q ↦ next (q.1.1, q.2)
  refine polyDelayEnumerable_iff.mpr ⟨start', next', S, fun Φ ↦ K Φ.1, ?_, ?_, fun Φ ↦ ?_⟩
  · exact computableInPolyTime_iff.mpr ⟨{ Mstart with outputsFun := fun Φ ↦ Mstart.outputsFun Φ.1 }⟩
  · refine computableInPolyTime_iff.mpr ⟨{ Mnext with outputsFun := fun q ↦ ?_ }⟩
    have heq : encodeProdList (encodeFinHornCNF ∘ Subtype.val) (id : List Bool → List Bool) q =
        encodeProdList encodeFinHornCNF (id : List Bool → List Bool) (q.1.1, q.2) := by
      rw [encodeProdList_apply, encodeProdList_apply]; rfl
    simpa only [heq] using Mnext.outputsFun (q.1.1, q.2)
  · have hst : ∀ k, enumState start' next' Φ k = enumState start next Φ.1 k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => simp [enumState_succ, next', ih]
    have hout : ∀ m, enumOutputs start' next' Φ m = enumOutputs start next Φ.1 m := fun m ↦ by
      simp [enumOutputs_def, next', hst]
    simpa [hst, hout] using hspec Φ.1

/-- Non-vacuity witness for `polyDelayEnumerable_implicateSets_definiteHornCNF`: there exists a
definite Horn CNF `Φ` whose enumerated implicate-set solution family has cardinality at least `2`
and separates implicate sets from non-implicate sets. -/
theorem exists_implicateSets_hornCNF_witness :
    ∃ Φ : FinHornCNF,
      IsDefiniteHornCNF Φ.toFinset ∧
        2 ≤ ((implicateSets (evalHornCNF Φ.toFinset)).image (bitVec Φ.numVars)).card ∧
        bitVec Φ.numVars ∅ ∈ (implicateSets (evalHornCNF Φ.toFinset)).image (bitVec Φ.numVars) ∧
        bitVec Φ.numVars Finset.univ ∈
          (implicateSets (evalHornCNF Φ.toFinset)).image (bitVec Φ.numVars) ∧
        ∃ s : Finset (Fin Φ.numVars), s.card = 1 ∧
          bitVec Φ.numVars s ∉
            (implicateSets (evalHornCNF Φ.toFinset)).image (bitVec Φ.numVars) := by
  let Φ : FinHornCNF := ⟨2, [({0}, 1), ({1}, 0)]⟩
  have hdef : IsDefiniteHornCNF Φ.toFinset := FinHornCNF.isDefiniteBool_eq_true_iff.mp rfl
  have hΦeq : Φ.toFinset = circularCNF ({{0, 1}} : Finset (Finset (Fin 2))) := by decide
  have h0 : (∅ : Finset (Fin 2)) ∈ implicateSets (evalHornCNF Φ.toFinset) :=
    empty_mem_implicateSets _
  have hu : (Finset.univ : Finset (Fin 2)) ∈ implicateSets (evalHornCNF Φ.toFinset) := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, hΦeq]
    exact subset_implicateSets_circularCNF _ (Finset.mem_singleton_self _)
  have h0not : ({0} : Finset (Fin 2)) ∉ implicateSets (evalHornCNF Φ.toFinset) := by
    intro hmem
    have hT : (∅ : Finset (Fin 2)) ∈ trueFinset (evalHornCNF Φ.toFinset) := by
      rw [mem_trueFinset_iff]; decide
    exact card_sdiff_ne_one_of_mem_implicateSets hmem hT (by decide)
  have hmem0 := Finset.mem_image_of_mem (bitVec Φ.numVars) h0
  have hmemu := Finset.mem_image_of_mem (bitVec Φ.numVars) hu
  have hne : bitVec Φ.numVars (∅ : Finset (Fin 2)) ≠ bitVec Φ.numVars Finset.univ := by decide
  have hsub2 : ({bitVec Φ.numVars (∅ : Finset (Fin 2)), bitVec Φ.numVars Finset.univ} :
      Finset (List Bool)) ⊆ (implicateSets (evalHornCNF Φ.toFinset)).image (bitVec Φ.numVars) :=
    Finset.insert_subset_iff.mpr ⟨hmem0, Finset.singleton_subset_iff.mpr hmemu⟩
  have hcard : 2 ≤ ((implicateSets (evalHornCNF Φ.toFinset)).image (bitVec Φ.numVars)).card := by
    calc 2 = ({bitVec Φ.numVars (∅ : Finset (Fin 2)), bitVec Φ.numVars Finset.univ} :
        Finset (List Bool)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub2
  refine ⟨Φ, hdef, hcard, hmem0, hmemu, ({0} : Finset (Fin 2)), by decide, fun hmem ↦ ?_⟩
  obtain ⟨I, hI, hIeq⟩ := Finset.mem_image.mp hmem
  exact h0not ((bitVec_injective Φ.numVars hIeq) ▸ hI)

end ImplicateSetEnum

end Papers.arxiv_2301_05461
