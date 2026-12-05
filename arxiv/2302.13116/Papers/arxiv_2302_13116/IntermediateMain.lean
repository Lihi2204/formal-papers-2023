module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.OracleEval
public import Papers.arxiv_2302_13116.IntermediateRed
public import Papers.arxiv_2302_13116.IntermediateGram
public import Papers.arxiv_2302_13116.UpperBoundAC0
import Mathlib.Tactic.FinCases

/-!
# Lemma `L main intermediate` and Theorem `thm equiv union` (Section 5.4)

This module completes the intermediate-VPL equivalence branch of Section 5.4 of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* **Lemma `L main intermediate`** (`longversion.tex:6121`, `lang_cdReduces_biUnion_langMe`):
  for every weakly length-synchronous, quasi-aperiodic VPL $L$,
  $L \le_{\mathrm{cd}} \biguplus_{e \in \mathcal{Z}} M_e$.
* **Effective grammar synthesis (`computeIntermediateGrammars`)** and **Theorem `thm equiv union`**
  (`longversion.tex:5506`, `thm_equiv_union`): given a DVPA $A$ recognizing a weakly
  length-synchronous, non-length-synchronous, quasi-aperiodic VPL $L(A)$, effectively computes
  nonempty vertically visibly pushdown grammars $G_1, \dots, G_m$ each generating an intermediate
  VPL such that $L(A) \equiv_{\mathrm{cd}} \biguplus_{i=1}^m L(G_i)$.

## Main definitions

* `computeIntermediateGrammars`

## Main results

* `lang_cdReduces_biUnion_langMe`: Lemma `L main intermediate` (`longversion.tex:6121`)
* `thm_equiv_union`: Theorem `thm equiv union` (`longversion.tex:5506`)
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Lemma `L main intermediate`: $L \le_{\mathrm{cd}} \biguplus_{e \in \mathcal{Z}} M_e$ -/

/-- **Lemma `L main intermediate`** (`longversion.tex:6121`): if $L \subseteq \Sigma^\triangle$
is a weakly length-synchronous, quasi-aperiodic VPL, then
$L \le_{\mathrm{cd}} \biguplus_{e \in \mathcal{Z}} M_e$. -/
theorem lang_cdReduces_biUnion_langMe {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α}
    (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (NonSyncReachableO V L ⊕ Option α))
    (hvpl : IsVPL V L) (hwls : IsWeaklyLengthSynchronousVPL V L)
    (hqa : IsQuasiAperiodicVPL V L) :
    CDReduces Eα Esum L (disjointUnionLang fun z : NonSyncReachableO V L => langMe V L z.1) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨hfinR, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  have : Fintype (SyntacticR V L) := Fintype.ofFinite _
  have : Fintype (syntacticExtAlgebra V L).O := Fintype.ofFinite _
  obtain ⟨dL, hdL⟩ := bounded_nestingDepth_of_weaklyLengthSynchronous hvpl hwls
  have hHoriz : ∀ r : SyntacticR V L, WordFOFormula.InFOPlus (evalHorizLang V L r) := fun r =>
    let ⟨hreg, hq⟩ := evalHorizLang_quasiAperiodic (fun _ hw => hvpl.wellMatched hw) hfinR hqa r
    inFOPlus_of_regular_quasiAperiodic hreg hq
  have hVert : ∀ e : (syntacticExtAlgebra V L).O, IsVertSyncO V L e →
      WordFOFormula.InFOPlus (evalVertLang V L e) := fun e hsync =>
    let ⟨hreg, hq⟩ := evalVertLang_quasiAperiodic (fun _ hw => hvpl.wellMatched hw) hfinR hqa e
      (fun f hf hidem hfac => hsync f hf hidem hfac)
    inFOPlus_of_regular_quasiAperiodic hreg hq
  choose hForm hh_fo hh_lang using hHoriz
  let vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0 := fun e =>
    if h : IsVertSyncO V L e then Classical.choose (hVert e h) else .falsum
  have hv_ok : ∀ e : (syntacticExtAlgebra V L).O, IsVertSyncO V L e →
      (vForm e).IsFOPlus ∧ (vForm e).language = evalVertLang V L e := fun e he => by
    dsimp only [vForm]; simp only [he, ↓reduceDIte]
    exact Classical.choose_spec (hVert e he)
  let Z := NonSyncReachableO V L
  let O : Z → Language (Option α) := fun z => langMe V L z.1
  let η := (oracleEvalFormulaPair V L hForm vForm dL).1
  let emptyClause : OracleFOFormula α Z 0 :=
    if ([] : List α) ∈ L then
      OracleFOFormula.not (.ex (OracleFOFormula.ofWordFO (WordFOFormula.eqOfAdd 0 0)))
    else .falsum
  let nonemptyClause : OracleFOFormula α Z 0 :=
    .ex (.ex (OracleFOFormula.and
      (OracleFOFormula.all (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 2)))
      (OracleFOFormula.and
        (OracleFOFormula.all (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 2 1)))
        (OracleFOFormula.listOr (Finset.univ.toList.filterMap fun r : SyntacticR V L =>
          if r ∈ syntacticAccept V L then some (η r) else none)))))
  let φ : OracleFOFormula α Z 0 := OracleFOFormula.or emptyClause nonemptyClause
  obtain ⟨μ, hμ_arb, hμ_approx⟩ := approxMatching_oracle_of_wls hvpl hwls
  let ψ : OracleFOFormula α Z 0 := OracleFOFormula.substMatch μ φ
  have hψ_arb : ψ.IsOracleFOArb := OracleFOFormula.isOracleFOArb_substMatch hμ_arb φ
  have hacc_iff : ∀ w : WellMatchedWord V,
      (syntacticHom V L).toFunR w ∈ syntacticAccept V L ↔ w.val ∈ L := by
    obtain ⟨_, F, hF⟩ := syntacticHom_recognizes (fun _ hw => hvpl.wellMatched hw)
    intro w
    constructor
    · rintro ⟨w', hw'L, heq⟩
      exact (hF w).mpr (heq ▸ (hF w').mp hw'L)
    · intro hwL; exact ⟨w, hwL, rfl⟩
  have hlang : ψ.language O = L := by
    apply Set.ext; intro w
    change ψ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) O Fin.elim0 ↔ w ∈ L
    dsimp only [ψ]
    let Mw : Fin w.length → Fin w.length → Prop :=
      fun i j => μ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) O ![i, j]
    rw [OracleFOFormula.realize_substMatch (M := Mw) (fun _ _ => Iff.rfl)]
    have hpair := realize_oracleEvalFormulaPair V L hh_fo hh_lang hv_ok w Mw (hμ_approx.2 w) dL
    cases w with
    | nil =>
      simp only [φ, emptyClause, nonemptyClause, OracleFOFormula.realize_or,
              OracleFOFormula.realize_ex]
      constructor
      · rintro (he | ⟨x, _⟩)
        · split_ifs at he with h0
          · exact h0
          · exact False.elim he
        · exact Fin.elim0 x
      · intro h0
        left
        simp only [h0, ↓reduceIte, OracleFOFormula.realize_not,
                OracleFOFormula.realize_ex]
        rintro ⟨x, _⟩; exact Fin.elim0 x
    | cons a rest =>
      let w := a :: rest
      have hw_len : w.length = rest.length + 1 := rfl
      let m := rest.length
      let x0 : Fin w.length := ⟨0, by omega⟩
      let xm : Fin w.length := ⟨m, by omega⟩
      have hslice_all : (w.drop x0.val).take (xm.val - x0.val + 1) = w := by
        simp [x0, xm, m, hw_len]
      simp only [φ, emptyClause, nonemptyClause, OracleFOFormula.realize_or,
              OracleFOFormula.realize_ex, OracleFOFormula.realize_and,
                OracleFOFormula.realize_all,
        OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_leOfAdd,
        OracleFOFormula.realize_listOr, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ,
        true_and]
      constructor
      · rintro (he | ⟨x, y, hx0, hym, _, ⟨r, hopt⟩, hηr⟩)
        · exfalso
          split_ifs at he with h0
          · simp only [OracleFOFormula.realize_not,
                  OracleFOFormula.realize_ex,
              OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_eqOfAdd] at he
            exact he ⟨x0, trivial⟩
          · exact he
        · split_ifs at hopt with hr_acc
          injection hopt with hform; subst hform
          have hx_eq : x = x0 := Fin.ext (Nat.eq_zero_of_le_zero (hx0 x0))
          have hy_eq : y = xm := Fin.ext (le_antisymm
            (by have hy := y.isLt; simp only [List.length_cons] at hy; dsimp only [xm, m]; omega)
            (hym xm))
          subst hx_eq; subst hy_eq
          have hsnoc : Fin.snoc (α := fun _ => Fin w.length)
              (Fin.snoc (Fin.elim0 : Fin 0 → Fin w.length) x0) xm = ![x0, xm] := by
            funext k; fin_cases k <;> rfl
          rw [hsnoc] at hηr
          obtain ⟨_, hwm, hev⟩ := (hpair.1 x0 xm r).1 hηr
          have hwm_w : WellMatched V w := hslice_all ▸ hwm
          have hEqW : (⟨(w.drop x0.val).take (xm.val - x0.val + 1), hwm⟩ : WellMatchedWord V) =
              ⟨w, hwm_w⟩ := WellMatchedWord.ext hslice_all
          rw [hEqW] at hev
          exact (hacc_iff ⟨w, hwm_w⟩).mp (hev.symm ▸ hr_acc)
      · intro hwL
        right
        have hwm_w : WellMatched V w := hvpl.wellMatched hwL
        have hwm_sl : WellMatched V ((w.drop x0.val).take (xm.val - x0.val + 1)) :=
          hslice_all.symm ▸ hwm_w
        have hEqW : (⟨(w.drop x0.val).take (xm.val - x0.val + 1), hwm_sl⟩ : WellMatchedWord V) =
            ⟨w, hwm_w⟩ := WellMatchedWord.ext hslice_all
        let r := (syntacticHom V L).toFunR ⟨w, hwm_w⟩
        have hr_acc : r ∈ syntacticAccept V L := (hacc_iff ⟨w, hwm_w⟩).mpr hwL
        have hr_reach : IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L) r :=
          ⟨1, hr_acc⟩
        have hsnoc : Fin.snoc (α := fun _ => Fin w.length)
            (Fin.snoc (Fin.elim0 : Fin 0 → Fin w.length) x0) xm = ![x0, xm] := by
          funext k; fin_cases k <;> rfl
        refine ⟨x0, xm, fun z => Nat.zero_le z.val, fun z => ?_,
          η r, ⟨r, by simp only [hr_acc, ↓reduceIte]⟩, ?_⟩
        · change z.val ≤ xm.val
          have hz := z.isLt; simp only [List.length_cons] at hz; dsimp only [xm, m]; omega
        rw [hsnoc]
        exact (hpair.1 x0 xm r).2 (hμ_approx.1 w hwL) (Nat.zero_le m) hwm_sl hr_reach
          (by rw [hEqW]; exact hdL ⟨w, hwm_w⟩ hwL) (by rw [hEqW])
  have hred := OracleFOFormula.cdReduces_of_oracleFO Eα Esum O ψ hψ_arb
  rwa [hlang] at hred

/-! ### Effective synthesis `computeIntermediateGrammars` and Theorem `thm equiv union` -/

/-- Computable list of vertically visibly pushdown grammars $G_1, \dots, G_m$ over
`upsilonVPAlphabet V` for the intermediate case of Theorem `thm equiv union`
(`longversion.tex:5506–5702`). -/
def computeIntermediateGrammars {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ] {V : VPAlphabet α} (A : DVPA V Q Γ) :
    List (VertVPGrammar (upsilonVPAlphabet V)) :=
  let f := computedSyntacticHom A
  let Fb := computedSyntacticAccept A
  let n := extPumpingConst (ComputedSyntacticR A)
  (computeNonSyncReachable f Fb).map fun e => computeVVPG f e n

private theorem computeIntermediateGrammars_length {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ] {V : VPAlphabet α} (A : DVPA V Q Γ) :
    (computeIntermediateGrammars A).length =
      (computeNonSyncReachable (computedSyntacticHom A) (computedSyntacticAccept A)).length := by
  simp only [computeIntermediateGrammars, List.length_map]

private theorem computeIntermediateGrammars_getElem {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ] {V : VPAlphabet α} (A : DVPA V Q Γ)
    (i : ℕ) (hi : i < (computeIntermediateGrammars A).length) :
    (computeIntermediateGrammars A)[i]'hi =
      computeVVPG (computedSyntacticHom A)
        ((computeNonSyncReachable (computedSyntacticHom A)
          (computedSyntacticAccept A))[i]'(by
            rw [← computeIntermediateGrammars_length A]; exact hi))
        (extPumpingConst (ComputedSyntacticR A)) := by
  simp only [computeIntermediateGrammars, List.getElem_map]

/-- **Theorem `thm equiv union`** (`longversion.tex:5506`): given a DVPA `A` recognizing a weakly
length-synchronous, non-length-synchronous, quasi-aperiodic VPL `L = A.language`,
`Gs := computeIntermediateGrammars A` is a nonempty computable list of vertically visibly
pushdown grammars each generating an intermediate VPL such that
$L(A) \equiv_{\mathrm{cd}} \biguplus_{i} L(G_i)$. -/
theorem thm_equiv_union {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ] {V : VPAlphabet α} (A : DVPA V Q Γ)
    (Eα : AlphabetEncoding α)
    (Eunion : AlphabetEncoding (Fin (computeIntermediateGrammars A).length ⊕ UpsilonAlpha α))
    (hwls : IsWeaklyLengthSynchronousVPL V A.language)
    (hnls : ¬ IsLengthSynchronousVPL V A.language)
    (hqa : IsQuasiAperiodicVPL V A.language) :
    let Gs := computeIntermediateGrammars A
    0 < Gs.length ∧
    (∀ i : Fin Gs.length, IntermediateVPL (upsilonVPAlphabet V) Gs[i].language) ∧
    CDEquiv Eα Eunion A.language (disjointUnionLang fun i : Fin Gs.length => Gs[i].language) := by
  have : Finite α := Finite.of_fintype α
  have hvpl : IsVPL V A.language :=
    ⟨Q, Γ, inferInstance, Classical.decEq Q, inferInstance, Classical.decEq Γ, A, rfl⟩
  obtain ⟨hfinR, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  have : Fintype (SyntacticR V A.language) := Fintype.ofFinite _
  have : Fintype (syntacticExtAlgebra V A.language).O := Fintype.ofFinite _
  obtain ⟨iso, hisoR, hisoO, hcomp, hFb⟩ := computedSyntactic_iso A
  let f := computedSyntacticHom A
  let Fb := computedSyntacticAccept A
  let n := extPumpingConst (ComputedSyntacticR A)
  let Zlist := computeNonSyncReachable f Fb
  let Gs := computeIntermediateGrammars A
  have hlenGs : Gs.length = Zlist.length := computeIntermediateGrammars_length A
  have hstab_iff : ∀ (e : (computedSyntacticExtAlgebra A).O) (c : Context V),
      c ∈ stabCtx f e ↔ c ∈ stabCtx (syntacticHom V A.language) (iso.toFunO e) := by
    intro e c
    change e * f.toFunO c = e ↔ iso.toFunO e * (syntacticHom V A.language).toFunO c = iso.toFunO e
    have hc : (syntacticHom V A.language).toFunO c = iso.toFunO (f.toFunO c) := by
      rw [← hcomp]; rfl
    rw [hc, ← map_mul]
    exact ⟨fun h => congrArg iso.toFunO h, fun h => hisoO.1 h⟩
  have hls_iff : ∀ e : (computedSyntacticExtAlgebra A).O,
      IsLengthSynchronousSet (stabCtx f e) ↔
        IsLengthSynchronousSet (stabCtx (syntacticHom V A.language) (iso.toFunO e)) := by
    intro e
    constructor
    · intro h c₁ hc₁ c₂ hc₂ hd₁ hd₂
      exact h c₁ ((hstab_iff e c₁).mpr hc₁) c₂ ((hstab_iff e c₂).mpr hc₂) hd₁ hd₂
    · intro h c₁ hc₁ c₂ hc₂ hd₁ hd₂
      exact h c₁ ((hstab_iff e c₁).mp hc₁) c₂ ((hstab_iff e c₂).mp hc₂) hd₁ hd₂
  have hreach_iff : ∀ e : (computedSyntacticExtAlgebra A).O,
      IsReachableO (computedSyntacticExtAlgebra A) { r | Fb r = true } e ↔
        IsReachableO (syntacticExtAlgebra V A.language) (syntacticAccept V A.language)
          (iso.toFunO e) := by
    intro e
    constructor
    · rintro ⟨r, g, hacc⟩
      refine ⟨iso.toFunR r, iso.toFunO g, ?_⟩
      rw [iso.map_apply, iso.map_apply]
      exact (hFb _).mp hacc
    · rintro ⟨r', g', hacc⟩
      obtain ⟨r, rfl⟩ := hisoR.2 r'
      obtain ⟨g, rfl⟩ := hisoO.2 g'
      refine ⟨r, g, (hFb _).mpr ?_⟩
      change iso.toFunR (g.1 (e.1 r)) ∈ syntacticAccept V A.language
      rw [← iso.map_apply, ← iso.map_apply]
      exact hacc
  have hNe_eq : ∀ e : (computedSyntacticExtAlgebra A).O,
      langNeHom f e = langNe V A.language (iso.toFunO e) := by
    intro e; ext w
    change (w = [] ∨ ∃ c : Context V, 0 < c.delta ∧ c ∈ stabCtx f e ∧ w = daggerWord c) ↔
      (w = [] ∨ ∃ c : Context V, 0 < c.delta ∧
        c ∈ stabCtx (syntacticHom V A.language) (iso.toFunO e) ∧ w = daggerWord c)
    simp only [hstab_iff]
  have hn_syn : ∀ (e : (syntacticExtAlgebra V A.language).O),
      IsReachableO (syntacticExtAlgebra V A.language) (syntacticAccept V A.language) e →
      ∀ c : Context V, c ∈ stabCtx (syntacticHom V A.language) e → 0 < c.delta →
        (stairFactor c).hillsBoundedBy n := by
    intro e he_r c hc hd
    have hcard_eq : Fintype.card (ComputedSyntacticR A) = Fintype.card (SyntacticR V A.language) :=
      Fintype.card_congr (Equiv.ofBijective iso.toFunR hisoR)
    have hn_eq : n = extPumpingConst (SyntacticR V A.language) := by
      simp only [n, extPumpingConst_eq, hcard_eq]
    rw [hn_eq]
    exact stairFactor_hills_le_of_weaklyLengthSynchronous hwls he_r hc hd
  -- 1. `0 < Gs.length` since `nonSyncReachableSet V A.language` is nonempty.
  have hGs_pos : 0 < Gs.length := by
    obtain ⟨e_syn, he_r, he_nls⟩ := nonSyncReachable_nonempty_of_not_ls hvpl hnls
    obtain ⟨e, rfl⟩ := hisoO.2 e_syn
    have he_mem : e ∈ Zlist :=
      (mem_computeNonSyncReachable_iff f Fb e).mpr
        ⟨(hreach_iff e).mpr he_r, fun h => he_nls ((hls_iff e).mp h)⟩
    have : 0 < Zlist.length := List.length_pos_of_mem he_mem
    omega
  -- 2. Every `Gs[i].language` equals `langNe V A.language (iso.toFunO (Zlist[i]))` and is
  -- intermediate.
  have hGs_spec : ∀ i : Fin Gs.length,
      let e := Zlist[i.val]'(by omega)
      IntermediateVPL (upsilonVPAlphabet V) Gs[i].language ∧
      Gs[i].language = langNe V A.language (iso.toFunO e) ∧
      IsReachableO (syntacticExtAlgebra V A.language) (syntacticAccept V A.language)
        (iso.toFunO e) ∧
      ¬ IsLengthSynchronousSet (stabCtx (syntacticHom V A.language) (iso.toFunO e)) := by
    intro i
    let e := Zlist[i.val]'(by omega)
    have he_mem : e ∈ Zlist := List.getElem_mem _
    obtain ⟨he_r, he_nls⟩ := (mem_computeNonSyncReachable_iff f Fb e).mp he_mem
    have hlem := lemma_intermediate_N hvpl hwls hqa f Fb iso hisoR hisoO hcomp hFb he_r he_nls
    have hGeq : Gs[i] = computeVVPG f e n :=
      computeIntermediateGrammars_getElem A i.val i.isLt
    rw [hGeq, hlem.2.1]
    exact ⟨hlem.1, hNe_eq e, (hreach_iff e).mp he_r, fun h => he_nls ((hls_iff e).mpr h)⟩
  -- 3. Constant-depth equivalence `L(A) ≡_cd ⨄_i L(Gs[i])`.
  let Z := NonSyncReachableO V A.language
  have : Fintype Z := @Subtype.fintype _ _ (fun _ => Classical.propDecidable _) _
  let Eopt : AlphabetEncoding (Option α) := canonicalEncoding (Option α)
  let Eυ : AlphabetEncoding (UpsilonAlpha α) := canonicalEncoding (UpsilonAlpha α)
  let EsumM : AlphabetEncoding (Z ⊕ Option α) := canonicalEncoding (Z ⊕ Option α)
  have hL_to_M : CDReduces Eα EsumM A.language
      (disjointUnionLang fun z : Z => langMe V A.language z.1) :=
    lang_cdReduces_biUnion_langMe Eα EsumM hvpl hwls hqa
  have hM_to_G : CDReduces EsumM Eunion
      (disjointUnionLang fun z : Z => langMe V A.language z.1)
      (disjointUnionLang fun i : Fin Gs.length => Gs[i].language) := by
    refine disjointUnionLang_cdReduces_of_forall Eopt EsumM Eunion _ _ fun z => ?_
    obtain ⟨e, he_iso⟩ := hisoO.2 z.1
    have he_mem : e ∈ Zlist :=
      (mem_computeNonSyncReachable_iff f Fb e).mpr
        ⟨(hreach_iff e).mpr (he_iso.symm ▸ z.2.1),
         fun h => z.2.2 (he_iso ▸ (hls_iff e).mp h)⟩
    obtain ⟨idx, hidx, hZidx⟩ := List.getElem_of_mem he_mem
    let i : Fin Gs.length := ⟨idx, by omega⟩
    have hlang_i : Gs[i].language = langNe V A.language z.1 := by
      have hsp := (hGs_spec i).2.1
      have heq_e : Zlist[i.val]'(by omega) = e := hZidx
      rw [hsp, heq_e, he_iso]
    have hMe_Ne : CDReduces Eopt Eυ (langMe V A.language z.1) (langNe V A.language z.1) :=
      langMe_cdReduces_langNe Eopt Eυ (hn_syn z.1 z.2.1)
    have hNe_union : CDReduces Eυ Eunion (langNe V A.language z.1)
        (disjointUnionLang fun j : Fin Gs.length => Gs[j].language) := by
      rw [← hlang_i]
      exact disjointUnionLang_cdReduces_inj Eυ Eunion (fun j : Fin Gs.length => Gs[j].language) i
    exact hMe_Ne.trans hNe_union
  have hG_to_L : CDReduces Eunion Eα
      (disjointUnionLang fun i : Fin Gs.length => Gs[i].language) A.language := by
    refine disjointUnionLang_cdReduces_of_forall Eυ Eunion Eα _ _ fun i => ?_
    let e := Zlist[i.val]'(by rw [← hlenGs]; exact i.isLt)
    have hsp := hGs_spec i
    rw [hsp.2.1]
    have hNe_Me : CDReduces Eυ Eopt (langNe V A.language (iso.toFunO e))
        (langMe V A.language (iso.toFunO e)) :=
      langNe_cdReduces_langMe Eυ Eopt (hn_syn (iso.toFunO e) hsp.2.2.1)
    have hMe_L : CDReduces Eopt Eα (langMe V A.language (iso.toFunO e)) A.language :=
      langMe_cdReduces_L hvpl hwls Eopt Eα hsp.2.2.1
    exact hNe_Me.trans hMe_L
  exact ⟨hGs_pos, fun i => (hGs_spec i).1, hL_to_M.trans hM_to_G, hG_to_L⟩

end Papers.arxiv_2302_13116
