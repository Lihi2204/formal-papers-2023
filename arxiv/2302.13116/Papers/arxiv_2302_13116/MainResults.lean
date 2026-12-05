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

public import Papers.arxiv_2302_13116.IntermediateMain
public import Papers.arxiv_2302_13116.IntermediateSMEff
public import Papers.arxiv_2302_13116.LowerBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Classification Theorem, Open Conjectures, and $m$-VCA Corollary

This module proves the headline classification results of *"The $\mathsf{AC}^0$-Complexity Of
Visibly Pushdown Languages"* (Göller & Grosshans, `arXiv:2302.13116`):

* **Theorem `thm main`** (`longversion.tex:803`, `classifyDVPA`, `thm_main`): an effective
  algorithm classifying any DVPA `A` into one of three mutually exclusive cases:
  1. $L(A) \in \mathsf{AC}^0$;
  2. an explicit $m \ge 2$ with $\mathsf{MOD}_m \le_{\mathrm{cd}} L(A)$ (hence
     $L(A) \notin \mathsf{AC}^0$);
  3. a nonempty list of vertically visibly pushdown grammars $G_1, \dots, G_r$ each generating an
     intermediate VPL with $L(A) \equiv_{\mathrm{cd}} \biguplus_{i=1}^r L(G_i)$, together with
     positive integers $k \neq l$ satisfying $\mathsf{SM}_{k, l} \le_{\mathrm{cd}} L(A)$.
* **Open Conjectures** (`longversion.tex:788, 821`): `ConjectureMain` and `ConjectureAllOrNone`,
  plus decidability of $L(A) \in \mathsf{AC}^0$ conditional on `ConjectureAllOrNone`
  (`decideInAC0GivenBit`, `inAC0_decidable_of_conjectureAllOrNone`).
* **Visibly Counter Automata ($m$-VCA) and Corollary `corollary OCA`**
  (`longversion.tex:826–862, 6759–6915`): formalization of $m$-VCAs (`VCA`, `VCA.Step`, `VCA.Run`,
  `VCA.language`), effective translation to a DVPA (`vcaToDVPA`, `vcaToDVPA_language`), the
  corrected associative monoid `VCAMonoid` and morphism `vcaMonoidHom`, equivalence of weak
  length-synchronicity and length-synchronicity for $m$-VCA languages (`vca_wls_iff_ls`), and the
  complete dichotomy algorithm (`classifyVCA`, `corollary_OCA`).

## Main definitions

* `VPLClassification`, `classifyDVPA`
* `ConjectureMain`, `ConjectureAllOrNone`, `decideInAC0GivenBit`
* `VCA`, `VCA.Step`, `VCA.Run`, `VCA.language`, `vcaToDVPA`
* `VCAMonoid`, `vcaMonoidHom`, `VCAClassification`, `classifyVCA`

## Main results

* `thm_main`: Theorem `thm main` (`longversion.tex:803`)
* `inAC0_decidable_of_conjectureAllOrNone` (`longversion.tex:819–823`)
* `vcaToDVPA_language`, `vca_wls_iff_ls`
* `corollary_OCA`: Corollary `corollary OCA` (`longversion.tex:855`)
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Syntactic-isomorphism transfer helpers for `computedSyntacticHom` -/

private theorem computedSyntactic_wls_iff {α Q Γ : Type} [FinEnum α]
    [FinEnum Q] [FinEnum Γ] {V : VPAlphabet α} (A : DVPA V Q Γ) :
    IsWeaklyLengthSynchronousHom (computedSyntacticHom A)
        { r | computedSyntacticAccept A r = true } ↔
      IsWeaklyLengthSynchronousVPL V A.language := by
  obtain ⟨iso, hbijR, hbijO, hcomp, hacc⟩ := computedSyntactic_iso A
  let f := computedSyntacticHom A
  let Fb := computedSyntacticAccept A
  have hO_eq : ∀ c : Context V, iso.toFunO (f.toFunO c) = (syntacticHom V A.language).toFunO c :=
    fun c => congrArg (fun h : FreeExtHom V (syntacticExtAlgebra V A.language) => h.toFunO c) hcomp
  have hreach_iff : ∀ e : (computedSyntacticExtAlgebra A).O,
      IsReachableO (computedSyntacticExtAlgebra A) { r | Fb r = true } e ↔
        IsReachableO (syntacticExtAlgebra V A.language) (syntacticAccept V A.language)
          (iso.toFunO e) := by
    intro e
    constructor
    · rintro ⟨r, g, hr⟩
      refine ⟨iso.toFunR r, iso.toFunO g, ?_⟩
      rw [iso.map_apply, iso.map_apply]
      exact (hacc _).mp hr
    · rintro ⟨r', g', hr'⟩
      obtain ⟨r, rfl⟩ := hbijR.2 r'
      obtain ⟨g, rfl⟩ := hbijO.2 g'
      refine ⟨r, g, (hacc _).mpr ?_⟩
      change iso.toFunR (g.1 (e.1 r)) ∈ syntacticAccept V A.language
      rw [← iso.map_apply, ← iso.map_apply]
      exact hr'
  constructor
  · intro hwls e he_reach he_idem c₁ hc₁ c₂ hc₂ hd₁ hd₂
    obtain ⟨e₀, rfl⟩ := hbijO.2 e
    have he₀_idem : e₀ * e₀ = e₀ := hbijO.1 (by rw [map_mul]; exact he_idem)
    exact hwls e₀ ((hreach_iff e₀).mpr he_reach) he₀_idem
      c₁ (hbijO.1 ((hO_eq c₁).trans hc₁)) c₂ (hbijO.1 ((hO_eq c₂).trans hc₂)) hd₁ hd₂
  · intro hwls e₀ he₀_reach he₀_idem c₁ hc₁ c₂ hc₂ hd₁ hd₂
    exact hwls (iso.toFunO e₀) ((hreach_iff e₀).mp he₀_reach)
      (by rw [← map_mul, he₀_idem])
      c₁ ((hO_eq c₁).symm.trans (congrArg iso.toFunO hc₁))
      c₂ ((hO_eq c₂).symm.trans (congrArg iso.toFunO hc₂)) hd₁ hd₂

private theorem computedSyntactic_ls_iff {α Q Γ : Type} [FinEnum α]
    [FinEnum Q] [FinEnum Γ] {V : VPAlphabet α} (A : DVPA V Q Γ) :
    IsLengthSynchronousHom (computedSyntacticHom A)
        { r | computedSyntacticAccept A r = true } ↔
      IsLengthSynchronousVPL V A.language := by
  obtain ⟨iso, hbijR, hbijO, hcomp, hacc⟩ := computedSyntactic_iso A
  let f := computedSyntacticHom A
  let Fb := computedSyntacticAccept A
  have hO_eq : ∀ c : Context V, iso.toFunO (f.toFunO c) = (syntacticHom V A.language).toFunO c :=
    fun c => congrArg (fun h : FreeExtHom V (syntacticExtAlgebra V A.language) => h.toFunO c) hcomp
  have hreach_iff : ∀ e : (computedSyntacticExtAlgebra A).O,
      IsReachableO (computedSyntacticExtAlgebra A) { r | Fb r = true } e ↔
        IsReachableO (syntacticExtAlgebra V A.language) (syntacticAccept V A.language)
          (iso.toFunO e) := by
    intro e
    constructor
    · rintro ⟨r, g, hr⟩
      refine ⟨iso.toFunR r, iso.toFunO g, ?_⟩
      rw [iso.map_apply, iso.map_apply]
      exact (hacc _).mp hr
    · rintro ⟨r', g', hr'⟩
      obtain ⟨r, rfl⟩ := hbijR.2 r'
      obtain ⟨g, rfl⟩ := hbijO.2 g'
      refine ⟨r, g, (hacc _).mpr ?_⟩
      change iso.toFunR (g.1 (e.1 r)) ∈ syntacticAccept V A.language
      rw [← iso.map_apply, ← iso.map_apply]
      exact hr'
  constructor
  · intro hls e he_reach he_idem c₁ hc₁ c₂ hc₂ hd₁ hd₂
    obtain ⟨e₀, rfl⟩ := hbijO.2 e
    have he₀_idem : e₀ * e₀ = e₀ := hbijO.1 (by rw [map_mul]; exact he_idem)
    exact hls e₀ ((hreach_iff e₀).mpr he_reach) he₀_idem
      c₁ (hbijO.1 ((hO_eq c₁).trans hc₁)) c₂ (hbijO.1 ((hO_eq c₂).trans hc₂)) hd₁ hd₂
  · intro hls e₀ he₀_reach he₀_idem c₁ hc₁ c₂ hc₂ hd₁ hd₂
    exact hls (iso.toFunO e₀) ((hreach_iff e₀).mp he₀_reach)
      (by rw [← map_mul, he₀_idem])
      c₁ ((hO_eq c₁).symm.trans (congrArg iso.toFunO hc₁))
      c₂ ((hO_eq c₂).symm.trans (congrArg iso.toFunO hc₂)) hd₁ hd₂

/-! ### Theorem `thm main`: effective trichotomy for visibly pushdown languages -/

/-- Output datatype of the main classification algorithm `classifyDVPA` (Theorem `thm main`,
`longversion.tex:803`). -/
inductive VPLClassification {α : Type} (V : VPAlphabet α) : Type 1
  /-- $L(A) \in \mathsf{AC}^0$. -/
  | inAC0
  /-- $m \ge 2$ with $\mathsf{MOD}_m \le_{\mathrm{cd}} L(A)$
  (hence $L(A) \notin \mathsf{AC}^0$). -/
  | modHard (m : ℕ)
  /-- Vertically visibly pushdown grammars $G_1, \dots, G_r$ generating intermediate VPLs with
  $L(A) \equiv_{\mathrm{cd}} \biguplus_i L(G_i)$, together with $k \neq l$ satisfying
  $\mathsf{SM}_{k, l} \le_{\mathrm{cd}} L(A)$. -/
  | intermediate (Gs : List (VertVPGrammar (upsilonVPAlphabet V))) (k l : ℕ)

/-- Computable algorithm of Theorem `thm main` (`longversion.tex:803`): classifies any DVPA `A`
into `.inAC0`, `.modHard m`, or `.intermediate Gs k l`. -/
def classifyDVPA {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) : VPLClassification V :=
  let f := computedSyntacticHom A
  let Fb := computedSyntacticAccept A
  if !decideWeaklyLengthSynchronous f Fb then
    .modHard 2
  else
    match computeModPrime A with
    | some m => .modHard m
    | none =>
      match decideLengthSynchronous f Fb with
      | none => .inAC0
      | some _ =>
        let p := computeSMParams A
        .intermediate (computeIntermediateGrammars A) p.1 p.2

/-- Private helper characterizing `decideLengthSynchronous = none` vs `some` for a DVPA. -/
private theorem dvpa_ls_of_decide_none {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ] {V : VPAlphabet α} (A : DVPA V Q Γ)
    (h : decideLengthSynchronous (computedSyntacticHom A) (computedSyntacticAccept A) = none) :
    IsLengthSynchronousVPL V A.language :=
  (computedSyntactic_ls_iff A).mp ((decideLengthSynchronous_spec _ _).1.mp h)

private theorem dvpa_not_ls_of_decide_some {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ] {V : VPAlphabet α} (A : DVPA V Q Γ)
    {quad : ℕ × ℕ × ℕ × ℕ}
    (h : decideLengthSynchronous (computedSyntacticHom A) (computedSyntacticAccept A) = some quad) :
    ¬ IsLengthSynchronousVPL V A.language := by
  intro hls
  have h1 := (decideLengthSynchronous_spec (computedSyntacticHom A)
    (computedSyntacticAccept A)).1.mpr ((computedSyntactic_ls_iff A).mpr hls)
  rw [h] at h1; cases h1

/-- **Theorem `thm main`** (`longversion.tex:803`): soundness of `classifyDVPA` on every DVPA `A`
and every alphabet encoding `Eα`, `Esm`. -/
theorem thm_main {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ)
    (Eα : AlphabetEncoding α) (Esm : AlphabetEncoding SMAlphabet) :
    (classifyDVPA A = .inAC0 → InAC0 Eα A.language) ∧
    (∀ m : ℕ, classifyDVPA A = .modHard m →
      2 ≤ m ∧ CDReduces boolEncoding Eα (modLang m) A.language ∧ ¬ InAC0 Eα A.language) ∧
    (∀ (Gs : List (VertVPGrammar (upsilonVPAlphabet V))) (k l : ℕ),
      classifyDVPA A = .intermediate Gs k l →
      0 < Gs.length ∧
      (∀ i : Fin Gs.length, IntermediateVPL (upsilonVPAlphabet V) Gs[i].language) ∧
      (∀ Eunion : AlphabetEncoding (Fin Gs.length ⊕ UpsilonAlpha α),
        CDEquiv Eα Eunion A.language
          (disjointUnionLang fun i : Fin Gs.length => Gs[i].language)) ∧
      0 < k ∧ 0 < l ∧ k ≠ l ∧ CDReduces Esm Eα (smLang k l) A.language) := by
  have : Finite α := Finite.of_fintype α
  have hvpl : IsVPL V A.language :=
    ⟨Q, Γ, inferInstance, inferInstance, inferInstance, inferInstance, A, rfl⟩
  unfold classifyDVPA
  dsimp only
  cases hwls_b : decideWeaklyLengthSynchronous (computedSyntacticHom A)
      (computedSyntacticAccept A) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    have hnot_wls : ¬ IsWeaklyLengthSynchronousVPL V A.language := by
      intro hwls
      have h1 := (computedSyntactic_wls_iff A).mpr hwls
      have h2 := (decideWeaklyLengthSynchronous_iff _ _).mpr h1
      rw [hwls_b] at h2; cases h2
    have hprop := prop_not_wls Eα (fun _ hw => hvpl.wellMatched hw) hnot_wls
    refine ⟨(fun h => by cases h), ?_, (fun _ _ _ h => by cases h)⟩
    intro m hm; cases hm
    exact ⟨le_rfl, hprop.2.1 2 le_rfl, hprop.2.2⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hwls : IsWeaklyLengthSynchronousVPL V A.language :=
      (computedSyntactic_wls_iff A).mp ((decideWeaklyLengthSynchronous_iff _ _).mp hwls_b)
    cases hmod : computeModPrime A with
    | some m =>
      dsimp only
      have hspec := (computeModPrime_spec A Eα).2 m hmod
      refine ⟨(fun h => by cases h), ?_, (fun _ _ _ h => by cases h)⟩
      intro m' hm'; cases hm'
      exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2⟩
    | none =>
      have hqa : IsQuasiAperiodicVPL V A.language := (computeModPrime_spec A Eα).1.mp hmod
      cases hls_b : decideLengthSynchronous (computedSyntacticHom A)
          (computedSyntacticAccept A) with
      | none =>
        dsimp only
        refine ⟨fun _ => lengthSynchronous_and_quasiAperiodic_inAC0 Eα hvpl
          (dvpa_ls_of_decide_none A hls_b) hqa,
          (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      | some quad =>
        dsimp only
        have hnls := dvpa_not_ls_of_decide_some A hls_b
        have hsm := prop_SM_lowerbound A Esm Eα hwls hnls
        let E0 : AlphabetEncoding (Fin (computeIntermediateGrammars A).length ⊕ UpsilonAlpha α) :=
          canonicalEncoding _
        have hunion0 := thm_equiv_union A Eα E0 hwls hnls hqa
        refine ⟨(fun h => by cases h), (fun _ h => by cases h), ?_⟩
        intro Gs k l h; cases h
        exact ⟨hunion0.1, hunion0.2.1, fun Eunion =>
          (thm_equiv_union A Eα Eunion hwls hnls hqa).2.2, hsm.1, hsm.2.1, hsm.2.2.1, hsm.2.2.2⟩

/-- Complete case decomposition of `classifyDVPA A` linking each constructor to its exact
algebraic characterization. -/
private theorem classifyDVPA_cases {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ] {V : VPAlphabet α} (A : DVPA V Q Γ) :
    (classifyDVPA A = .inAC0 ∧
      IsLengthSynchronousVPL V A.language ∧ IsQuasiAperiodicVPL V A.language) ∨
    ((∃ m : ℕ, classifyDVPA A = .modHard m) ∧
      (¬ IsWeaklyLengthSynchronousVPL V A.language ∨ ¬ IsQuasiAperiodicVPL V A.language)) ∨
    ((∃ Gs k l, classifyDVPA A = .intermediate Gs k l) ∧
      IsWeaklyLengthSynchronousVPL V A.language ∧ IsQuasiAperiodicVPL V A.language ∧
        ¬ IsLengthSynchronousVPL V A.language) := by
  have : Finite α := Finite.of_fintype α
  let Eα : AlphabetEncoding α := canonicalEncoding α
  unfold classifyDVPA
  dsimp only
  cases hwls_b : decideWeaklyLengthSynchronous (computedSyntacticHom A)
      (computedSyntacticAccept A) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    refine Or.inr (Or.inl ⟨⟨2, rfl⟩, Or.inl fun hwls => ?_⟩)
    have h1 := (decideWeaklyLengthSynchronous_iff _ _).mpr ((computedSyntactic_wls_iff A).mpr hwls)
    rw [hwls_b] at h1; cases h1
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hwls : IsWeaklyLengthSynchronousVPL V A.language :=
      (computedSyntactic_wls_iff A).mp ((decideWeaklyLengthSynchronous_iff _ _).mp hwls_b)
    cases hmod : computeModPrime A with
    | some m =>
      refine Or.inr (Or.inl ⟨⟨m, rfl⟩, Or.inr fun hqa => ?_⟩)
      have h1 := (computeModPrime_spec A Eα).1.mpr hqa
      rw [hmod] at h1; cases h1
    | none =>
      have hqa : IsQuasiAperiodicVPL V A.language := (computeModPrime_spec A Eα).1.mp hmod
      cases hls_b : decideLengthSynchronous (computedSyntacticHom A)
          (computedSyntacticAccept A) with
      | none =>
        exact Or.inl ⟨rfl, dvpa_ls_of_decide_none A hls_b, hqa⟩
      | some _ =>
        exact Or.inr (Or.inr ⟨⟨_, _, _, rfl⟩, hwls, hqa, dvpa_not_ls_of_decide_some A hls_b⟩)

/-- Exact algebraic characterization of the `.inAC0` branch of `classifyDVPA`. -/
theorem classifyDVPA_eq_inAC0_iff {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    classifyDVPA A = .inAC0 ↔
      IsLengthSynchronousVPL V A.language ∧ IsQuasiAperiodicVPL V A.language := by
  rcases classifyDVPA_cases A with ⟨h1, h2⟩ | ⟨⟨m, hm⟩, h2⟩ | ⟨⟨Gs, k, l, hi⟩, _, _, hnls⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · rw [hm]; simp only [reduceCtorEq, false_iff]
    rintro ⟨hls, hqa⟩; exact h2.elim (fun h => h hls.weakly) (fun h => h hqa)
  · rw [hi]; simp only [reduceCtorEq, false_iff]; exact fun ⟨hls, _⟩ => hnls hls

/-- Exact algebraic characterization of the `.modHard` branch of `classifyDVPA`. -/
theorem classifyDVPA_isModHard_iff {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    (∃ m : ℕ, classifyDVPA A = .modHard m) ↔
      ¬ IsWeaklyLengthSynchronousVPL V A.language ∨ ¬ IsQuasiAperiodicVPL V A.language := by
  rcases classifyDVPA_cases A with ⟨h1, hls, hqa⟩ | ⟨h1, h2⟩ | ⟨⟨Gs, k, l, hi⟩, hwls, hqa, _⟩
  · rw [h1]; simp only [reduceCtorEq, exists_false, false_iff]
    exact fun h => h.elim (fun h => h hls.weakly) (fun h => h hqa)
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · rw [hi]; simp only [reduceCtorEq, exists_false, false_iff]
    exact fun h => h.elim (fun h => h hwls) (fun h => h hqa)

/-- Exact algebraic characterization of the `.intermediate` branch of `classifyDVPA`. -/
theorem classifyDVPA_isIntermediate_iff {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    (∃ Gs k l, classifyDVPA A = .intermediate Gs k l) ↔
      IsWeaklyLengthSynchronousVPL V A.language ∧ IsQuasiAperiodicVPL V A.language ∧
        ¬ IsLengthSynchronousVPL V A.language := by
  rcases classifyDVPA_cases A with ⟨h1, hls, _⟩ | ⟨⟨m, hm⟩, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; simp only [reduceCtorEq, exists_false, false_iff]; exact fun ⟨_, _, hnls⟩ => hnls hls
  · rw [hm]; simp only [reduceCtorEq, exists_false, false_iff]
    rintro ⟨hwls, hqa, _⟩; exact h2.elim (fun h => h hwls) (fun h => h hqa)
  · exact ⟨fun _ => h2, fun _ => h1⟩

/-! ### Open conjectures (`longversion.tex:788,
  821`) and conditional $\mathsf{AC}^0$ decidability -/

/-- **Conjecture `conjecture main`** (`longversion.tex:788`): there is no intermediate VPL that is
in $\mathsf{ACC}^0$ or $\mathsf{TC}^0$-hard under constant-depth reductions. -/
@[expose] def ConjectureMain : Prop :=
  ∀ (α : Type) [Finite α] (V : VPAlphabet α) (L : Language α) (E : AlphabetEncoding α),
    IntermediateVPL V L →
    ¬ InACC0 E L ∧ ¬ (∀ A ∈ TC0Poly, CDReducesBool A (encodeLang E L))

/-- **Second conjecture** (`longversion.tex:821`): either all intermediate VPLs lie in
$\mathsf{AC}^0$ or none of them do. -/
@[expose] def ConjectureAllOrNone : Prop :=
  (∀ (α : Type) [Finite α] (V : VPAlphabet α) (L : Language α) (E : AlphabetEncoding α),
    IntermediateVPL V L → InAC0 E L) ∨
  (∀ (α : Type) [Finite α] (V : VPAlphabet α) (L : Language α) (E : AlphabetEncoding α),
    IntermediateVPL V L → ¬ InAC0 E L)

/-- Computable decision procedure for $L(A) \in \mathsf{AC}^0$ parameterized by the single
boolean truth bit `interInAC0` of whether intermediate VPLs lie in $\mathsf{AC}^0$. -/
def decideInAC0GivenBit {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (interInAC0 : Bool) (A : DVPA V Q Γ) : Bool :=
  match classifyDVPA A with
  | .inAC0 => true
  | .modHard _ => false
  | .intermediate _ _ _ => interInAC0

private theorem emptyLang_inAC0 : (⊥ : Language Bool) ∈ AC0 := by
  refine ConstDepth.mem_iff.mpr ⟨1, fun _ => 1, by fun_prop, fun n => ?_⟩
  refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, fun x => ?_,
    Unbounded.depth_constCircuit_le _, by simp [Unbounded.size_constCircuit]⟩
  funext j
  rw [Subsingleton.elim j 0, single_apply, Unbounded.eval_constCircuit]
  symm
  rw [Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
  exact id

/-- Conditional decidability of $L(A) \in \mathsf{AC}^0$ under `ConjectureAllOrNone`
(`longversion.tex:819–823`): if either all intermediate VPLs are in $\mathsf{AC}^0$ or none are,
then there is a fixed bit `b : Bool` such that the computable algorithm `decideInAC0GivenBit b`
decides $L(A) \in \mathsf{AC}^0$ for every DVPA `A`. -/
theorem inAC0_decidable_of_conjectureAllOrNone (hconj : ConjectureAllOrNone) :
    ∃ b : Bool, ∀ {α Q Γ : Type} [FinEnum α] [DecidableEq α]
      [FinEnum Q] [FinEnum Γ]
      {V : VPAlphabet α} (A : DVPA V Q Γ) (Eα : AlphabetEncoding α),
      decideInAC0GivenBit b A = true ↔ InAC0 Eα A.language := by
  rcases hconj with hall | hnone
  · refine ⟨true, fun {α Q Γ} _ _ _ _ {V} A Eα => ?_⟩
    classical
    have : Finite α := Finite.of_fintype α
    have hmain := thm_main A Eα (canonicalEncoding SMAlphabet)
    unfold decideInAC0GivenBit
    cases hcls : classifyDVPA A with
    | inAC0 =>
      exact ⟨fun _ => hmain.1 hcls, fun _ => rfl⟩
    | modHard m =>
      exact ⟨(fun h => by cases h), fun h => False.elim ((hmain.2.1 m hcls).2.2 h)⟩
    | intermediate Gs k l =>
      obtain ⟨_, hGs_int, hEqv, _⟩ := hmain.2.2 Gs k l hcls
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      let Eυ : AlphabetEncoding (UpsilonAlpha α) := canonicalEncoding _
      let Eunion : AlphabetEncoding (Fin Gs.length ⊕ UpsilonAlpha α) := canonicalEncoding _
      have h_each : ∀ i : Fin Gs.length,
          CDReduces Eυ boolEncoding Gs[i].language (⊥ : Language Bool) := fun i =>
        CDReducesBool.of_mem_AC0 (hall (UpsilonAlpha α) (upsilonVPAlphabet V) Gs[i].language Eυ
          (hGs_int i))
      have h_union : CDReduces Eunion boolEncoding
          (disjointUnionLang fun i : Fin Gs.length => Gs[i].language) (⊥ : Language Bool) :=
        disjointUnionLang_cdReduces_of_forall Eυ Eunion boolEncoding _ _ h_each
      have h_red : CDReduces Eα boolEncoding A.language (⊥ : Language Bool) :=
        (hEqv Eunion).1.trans h_union
      have h_enc : encodeLang boolEncoding (⊥ : Language Bool) = ⊥ := by
        ext w; simp
      exact CDReducesBool.mem_AC0 (by simpa [cdReduces_iff, h_enc] using h_red) emptyLang_inAC0
  · refine ⟨false, fun {α Q Γ} _ _ _ _ {V} A Eα => ?_⟩
    classical
    have : Finite α := Finite.of_fintype α
    have hmain := thm_main A Eα (canonicalEncoding SMAlphabet)
    unfold decideInAC0GivenBit
    cases hcls : classifyDVPA A with
    | inAC0 =>
      exact ⟨fun _ => hmain.1 hcls, fun _ => rfl⟩
    | modHard m =>
      exact ⟨(fun h => by cases h), fun h => False.elim ((hmain.2.1 m hcls).2.2 h)⟩
    | intermediate Gs k l =>
      obtain ⟨hpos, hGs_int, hEqv, _⟩ := hmain.2.2 Gs k l hcls
      refine ⟨(fun h => by cases h), fun hAC0 => False.elim ?_⟩
      let Eυ : AlphabetEncoding (UpsilonAlpha α) := canonicalEncoding _
      let Eunion : AlphabetEncoding (Fin Gs.length ⊕ UpsilonAlpha α) := canonicalEncoding _
      let i0 : Fin Gs.length := ⟨0, hpos⟩
      have hred : CDReduces Eυ Eα Gs[i0].language A.language :=
        (disjointUnionLang_cdReduces_inj Eυ Eunion (fun i : Fin Gs.length => Gs[i].language) i0)
          |>.trans (hEqv Eunion).2
      have hG0_AC0 : InAC0 Eυ Gs[i0].language := CDReducesBool.mem_AC0 hred hAC0
      exact hnone (UpsilonAlpha α) (upsilonVPAlphabet V) Gs[i0].language Eυ (hGs_int i0) hG0_AC0

/-! ### Visibly counter automata ($m$-VCA) run theory (`longversion.tex:826–862`) -/

namespace VCA

variable {α Q : Type*} {V : VPAlphabet α} {m : ℕ}

/-- Single-letter configuration step $(q, n) \xrightarrow{x}_A (q', n')$ (`longversion.tex:837`). -/
@[expose] def Step (A : VCA V m Q) (x : α) (c₁ c₂ : Q × ℕ) : Prop :=
  c₂.1 = A.delta ⟨min c₁.2 m, by omega⟩ c₁.1 x ∧
    (c₂.2 : ℤ) = (c₁.2 : ℤ) + V.letterDelta x

/-- Multi-letter run $(q, n) \xrightarrow{w}_A (q', n')$ (`longversion.tex:840`). -/
@[expose] def Run (A : VCA V m Q) : List α → Q × ℕ → Q × ℕ → Prop
  | [], c₁, c₂ => c₁ = c₂
  | x :: w, c₁, c₂ => ∃ c', A.Step x c₁ c' ∧ A.Run w c' c₂

/-- Equivalence between `A.step` (`Defs.lean`) and the relational `A.Step`. -/
theorem step_eq_some_iff_Step (A : VCA V m Q) (x : α) (c₁ c₂ : Q × ℕ) :
    A.step c₁.1 c₁.2 x = some c₂ ↔ A.Step x c₁ c₂ := by
  rcases c₁ with ⟨q₁, n₁⟩
  unfold VCA.Step
  have hcl : VCA.clamp m n₁ = ⟨min n₁ m, by omega⟩ := Fin.ext (VCA.clamp_val m n₁)
  cases hk : V.kind x with
  | call =>
    rw [A.step_call q₁ n₁ hk, hcl, V.letterDelta_call hk]
    simp only [Option.some.injEq, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by omega⟩
  | int =>
    rw [A.step_int q₁ n₁ hk, hcl, V.letterDelta_int hk]
    simp only [Option.some.injEq, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by omega⟩
  | ret =>
    rw [V.letterDelta_ret hk]
    cases n₁ with
    | zero =>
      rw [A.step_ret_zero q₁ hk]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, h⟩; omega
    | succ n' =>
      rw [A.step_ret_succ q₁ n' hk, hcl]
      simp only [Option.some.injEq, Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2'⟩; exact ⟨h1.symm, by omega⟩
      · rintro ⟨h1, h2'⟩; exact ⟨h1.symm, by omega⟩

/-- Equivalence between `A.run` (`Defs.lean`) and the relational `A.Run`. -/
theorem run_eq_some_iff_Run (A : VCA V m Q) (w : List α) (c₁ c₂ : Q × ℕ) :
    A.run c₁.1 c₁.2 w = some c₂ ↔ A.Run w c₁ c₂ := by
  induction w generalizing c₁ with
  | nil => simp [VCA.run_nil, VCA.Run, eq_comm]
  | cons x w ih =>
    simp only [VCA.run_cons, VCA.Run]
    cases hs : A.step c₁.1 c₁.2 x with
    | none =>
      simp only [Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨c', hst, _⟩
      have := (step_eq_some_iff_Step A x c₁ c').mpr hst
      rw [hs] at this; cases this
    | some c' =>
      simp only [Option.bind_some]
      rw [ih c']
      constructor
      · intro hr; exact ⟨c', (step_eq_some_iff_Step A x c₁ c').mp hs, hr⟩
      · rintro ⟨c'', hst, hr⟩
        have heq : c' = c'' :=
          Option.some.inj (hs.symm.trans ((step_eq_some_iff_Step A x c₁ c'').mpr hst))
        exact heq ▸ hr

/-- Determinism of single-letter $m$-VCA steps. -/
theorem Step.unique {A : VCA V m Q} {x : α} {c c₁ c₂ : Q × ℕ}
    (h1 : A.Step x c c₁) (h2 : A.Step x c c₂) : c₁ = c₂ := by
  ext
  · rw [h1.1, h2.1]
  · have : (c₁.2 : ℤ) = (c₂.2 : ℤ) := h1.2.trans h2.2.symm
    omega

/-- Determinism of multi-letter $m$-VCA runs. -/
theorem Run.unique {A : VCA V m Q} {w : List α} {c c₁ c₂ : Q × ℕ}
    (h1 : A.Run w c c₁) (h2 : A.Run w c c₂) : c₁ = c₂ := by
  induction w generalizing c with
  | nil => exact h1.symm.trans h2
  | cons x w ih =>
    obtain ⟨c', hs1, hr1⟩ := h1
    obtain ⟨c'', hs2, hr2⟩ := h2
    rw [hs1.unique hs2] at hr1
    exact ih hr1 hr2

/-- Composition of $m$-VCA runs along word concatenation. -/
theorem Run.append {A : VCA V m Q} {u v : List α} {c₁ c₂ c₃ : Q × ℕ}
    (h1 : A.Run u c₁ c₂) (h2 : A.Run v c₂ c₃) : A.Run (u ++ v) c₁ c₃ := by
  induction u generalizing c₁ with
  | nil => exact h1 ▸ h2
  | cons x u ih =>
    obtain ⟨c', hs, hr⟩ := h1
    exact ⟨c', hs, ih hr⟩

/-- Splitting an $m$-VCA run across word concatenation. -/
theorem Run.split {A : VCA V m Q} {u v : List α} {c₁ c₃ : Q × ℕ}
    (h : A.Run (u ++ v) c₁ c₃) : ∃ c₂, A.Run u c₁ c₂ ∧ A.Run v c₂ c₃ := by
  induction u generalizing c₁ with
  | nil => exact ⟨c₁, rfl, h⟩
  | cons x u ih =>
    obtain ⟨c', hs, hr⟩ := h
    obtain ⟨c₂, h1, h2⟩ := ih hr
    exact ⟨c₂, ⟨c', hs, h1⟩, h2⟩

/-- Executable state-and-counter runner on valid non-negative-height words. -/
def exec (A : VCA V m Q) : Q → ℕ → List α → Q × ℕ
  | q, n, [] => (q, n)
  | q, n, x :: w =>
      let q' := A.delta ⟨min n m, by omega⟩ q x
      let n' := ((n : ℤ) + V.letterDelta x).toNat
      A.exec q' n' w

/-- On any word whose prefixes keep the counter non-negative from initial counter `n`,
`A.exec q n w` is the unique configuration reachable from `(q, n)` along `w`. -/
theorem run_exec {A : VCA V m Q} {q : Q} {n : ℕ} {w : List α}
    (hnn : ∀ p r, w = p ++ r → 0 ≤ (n : ℤ) + heightDelta V p) :
    A.Run w (q, n) (A.exec q n w) ∧
      ((A.exec q n w).2 : ℤ) = (n : ℤ) + heightDelta V w := by
  induction w generalizing q n with
  | nil => simp [Run, exec]
  | cons x w ih =>
    have hx_nn : 0 ≤ (n : ℤ) + V.letterDelta x := by
      simpa [heightDelta_singleton] using hnn [x] w rfl
    let q' := A.delta ⟨min n m, by omega⟩ q x
    let n' := ((n : ℤ) + V.letterDelta x).toNat
    have hn'_eq : (n' : ℤ) = (n : ℤ) + V.letterDelta x := Int.toNat_of_nonneg hx_nn
    have hnn' : ∀ p r, w = p ++ r → 0 ≤ (n' : ℤ) + heightDelta V p := by
      intro p r hpr
      have h1 := hnn (x :: p) r (by simp [hpr])
      rw [heightDelta_cons] at h1
      omega
    obtain ⟨hrun', hht'⟩ := ih hnn'
    refine ⟨⟨(q', n'), ⟨rfl, hn'_eq⟩, hrun'⟩, ?_⟩
    simp only [exec, heightDelta_cons]
    change ((A.exec q' n' w).2 : ℤ) = (n : ℤ) + (V.letterDelta x + heightDelta V w)
    omega

/-- Threshold invariance of `VCA.exec`: if every prefix of `w` satisfies `0 ≤ offset + Δ(p)` (with
`offset : ℕ`), then starting at `n₁ + offset` and `n₂ + offset` with `min n₁ m = min n₂ m`
produces the exact same final state! -/
theorem exec_fst_congr_min {A : VCA V m Q} {q : Q} {n₁ n₂ offset : ℕ} {w : List α}
    (hmin : min n₁ m = min n₂ m)
    (hnn : ∀ p r, w = p ++ r → 0 ≤ (offset : ℤ) + heightDelta V p) :
    (A.exec q (n₁ + offset) w).1 = (A.exec q (n₂ + offset) w).1 := by
  induction w generalizing q offset with
  | nil => rfl
  | cons x w ih =>
    have hx_nn : 0 ≤ (offset : ℤ) + V.letterDelta x := by
      simpa [heightDelta_singleton] using hnn [x] w rfl
    let offset' : ℕ := ((offset : ℤ) + V.letterDelta x).toNat
    have hoff' : (offset' : ℤ) = (offset : ℤ) + V.letterDelta x := Int.toNat_of_nonneg hx_nn
    have hmin_cur : min (n₁ + offset) m = min (n₂ + offset) m := by omega
    have hidx : (⟨min (n₁ + offset) m, by omega⟩ : Fin (m + 1)) =
        ⟨min (n₂ + offset) m, by omega⟩ := Fin.ext hmin_cur
    have h1 : ((n₁ + offset : ℕ) + V.letterDelta x).toNat = n₁ + offset' := by omega
    have h2 : ((n₂ + offset : ℕ) + V.letterDelta x).toNat = n₂ + offset' := by omega
    have hnn' : ∀ p r, w = p ++ r → 0 ≤ (offset' : ℤ) + heightDelta V p := by
      intro p r hpr
      have h0 := hnn (x :: p) r (by simp [hpr])
      rw [heightDelta_cons] at h0; omega
    simp only [exec, hidx, h1, h2]
    exact ih hnn'

end VCA

/-! ### Effective translation from $m$-VCA to DVPA (`longversion.tex:6762`) -/

/-- Effective translation of an $m$-VCA `A` to a DVPA over states `Q × Fin (m + 1)` and stack
alphabet `Option (Fin (m + 1))` (with bottom symbol `none`). -/
def vcaToDVPA {α Q : Type*} {V : VPAlphabet α} {m : ℕ} (A : VCA V m Q) :
    DVPA V (Q × Fin (m + 1)) (Option (Fin (m + 1))) where
  q0 := (A.q0, ⟨0, Nat.zero_lt_succ m⟩)
  final st := A.final st.1
  bot := none
  delta st a γ :=
    match V.kind a with
    | .call => ((A.delta st.2 st.1 a, ⟨min (st.2.val + 1) m, by omega⟩), [some st.2, γ])
    | .int => ((A.delta st.2 st.1 a, st.2), [γ])
    | .ret => ((A.delta st.2 st.1 a, γ.getD ⟨0, Nat.zero_lt_succ m⟩), [])
  call_spec st a γ ha := by
    refine ⟨(A.delta st.2 st.1 a, ⟨min (st.2.val + 1) m, by omega⟩), some st.2, by simp, ?_⟩
    change (match V.kind a with | .call => _ | .int => _ | .ret => _) = _
    rw [show V.kind a = .call from ha]
  ret_spec st a γ ha := by
    refine ⟨(A.delta st.2 st.1 a, γ.getD ⟨0, Nat.zero_lt_succ m⟩), ?_⟩
    change (match V.kind a with | .call => _ | .int => _ | .ret => _) = _
    rw [show V.kind a = .ret from ha]
  int_spec st a γ ha := by
    refine ⟨(A.delta st.2 st.1 a, st.2), ?_⟩
    change (match V.kind a with | .call => _ | .int => _ | .ret => _) = _
    rw [show V.kind a = .int from ha]

private theorem vcaToDVPA_run_wellMatched {α Q : Type*} {V : VPAlphabet α} {m : ℕ}
    (A : VCA V m Q) {w : List α} (hw : WellMatched V w) :
    ∀ (q : Q) (n : ℕ) (β : List (Option (Fin (m + 1)))), β ≠ [] →
      ∃ q' : Q, A.Run w (q, n) (q', n) ∧
        (vcaToDVPA A).run (q, ⟨min n m, by omega⟩) w β = ((q', ⟨min n m, by omega⟩), β) := by
  induction hw with
  | nil =>
    intro q n β _
    exact ⟨q, rfl, by simp⟩
  | @int c hc =>
    intro q n β hβ
    cases β with
    | nil => exact absurd rfl hβ
    | cons γ β' =>
      refine ⟨A.delta ⟨min n m, by omega⟩ q c,
        ⟨(A.delta ⟨min n m, by omega⟩ q c, n), ⟨rfl, by rw [V.letterDelta_int hc]; simp⟩, rfl⟩, ?_⟩
      simp only [DVPA.run_cons_cons, DVPA.run_nil, vcaToDVPA, show V.kind c = .int from hc,
        List.singleton_append]
  | @wrap a b u ha hb hu ih =>
    intro q n β hβ
    cases β with
    | nil => exact absurd rfl hβ
    | cons γ β' =>
      let q₁ := A.delta ⟨min n m, by omega⟩ q a
      have hmin1 : (⟨min (min n m + 1) m, by omega⟩ : Fin (m + 1)) =
          ⟨min (n + 1) m, by omega⟩ := Fin.ext (by dsimp only; omega)
      obtain ⟨q₂, hrun_u, hdvpa_u⟩ :=
        ih q₁ (n + 1) (some ⟨min n m, by omega⟩ :: γ :: β') (by simp)
      let q₃ := A.delta ⟨min (n + 1) m, by omega⟩ q₂ b
      have hstep_a : A.Step a (q, n) (q₁, n + 1) :=
        ⟨rfl, by rw [V.letterDelta_call ha]; push_cast; ring⟩
      have hstep_b : A.Step b (q₂, n + 1) (q₃, n) :=
        ⟨rfl, by rw [V.letterDelta_ret hb]; push_cast; ring⟩
      refine ⟨q₃, ?_, ?_⟩
      · have h1 : A.Run ([a] ++ u) (q, n) (q₂, n + 1) :=
          VCA.Run.append (show A.Run [a] (q, n) (q₁, n + 1) from ⟨(q₁, n + 1), hstep_a, rfl⟩) hrun_u
        simpa [List.append_assoc] using VCA.Run.append h1
          (show A.Run [b] (q₂, n + 1) (q₃, n) from ⟨(q₃, n), hstep_b, rfl⟩)
      · have hδa : (vcaToDVPA A).delta (q, ⟨min n m, by omega⟩) a γ =
            ((q₁, ⟨min (n + 1) m, by omega⟩), [some ⟨min n m, by omega⟩, γ]) := by
          unfold vcaToDVPA; dsimp only; rw [show V.kind a = .call from ha]; simp [q₁, hmin1]
        have hδb : (vcaToDVPA A).delta (q₂, ⟨min (n + 1) m, by omega⟩) b
            (some ⟨min n m, by omega⟩) = ((q₃, ⟨min n m, by omega⟩), []) := by
          unfold vcaToDVPA; dsimp only; rw [show V.kind b = .ret from hb]; rfl
        rw [List.append_assoc, List.singleton_append, DVPA.run_cons_cons, hδa,
          List.cons_append, List.singleton_append, DVPA.run_append, hdvpa_u,
          DVPA.run_cons_cons, hδb, List.nil_append, DVPA.run_nil]
  | @append u v hu hv ihu ihv =>
    intro q n β hβ
    obtain ⟨q₁, hru, hdu⟩ := ihu q n β hβ
    obtain ⟨q₂, hrv, hdv⟩ := ihv q₁ n β hβ
    exact ⟨q₂, hru.append hrv, by rw [DVPA.run_append, hdu, hdv]⟩

/-- The DVPA `vcaToDVPA A` recognizes the exact same language as the $m$-VCA `A`. -/
theorem vcaToDVPA_language {α Q : Type*} {V : VPAlphabet α} {m : ℕ} (A : VCA V m Q) :
    (vcaToDVPA A).language = A.language := by
  ext w
  rw [VCA.mem_language]
  constructor
  · intro hw
    have hwm : WellMatched V w := (vcaToDVPA A).mem_language_wellMatched hw
    obtain ⟨q', hrun, hdvpa⟩ := vcaToDVPA_run_wellMatched A hwm A.q0 0 [none] (by simp)
    have h0 : (⟨min 0 m, by omega⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (by simp)
    rw [h0] at hdvpa
    rw [DVPA.mem_language] at hw
    have hfin : (vcaToDVPA A).final ((vcaToDVPA A).run (vcaToDVPA A).q0 w [(vcaToDVPA A).bot]).1 =
        true := hw.1
    change A.final ((vcaToDVPA A).run (A.q0, ⟨0, Nat.zero_lt_succ m⟩) w [none]).1.1 = true at hfin
    rw [hdvpa] at hfin
    exact ⟨hwm, q', hfin, (A.run_eq_some_iff_Run w (A.q0, 0) (q', 0)).mpr hrun⟩
  · rintro ⟨hwm, q', hfin, hrun_opt⟩
    have hrun := (A.run_eq_some_iff_Run w (A.q0, 0) (q', 0)).mp hrun_opt
    obtain ⟨q'', hrun', hdvpa⟩ := vcaToDVPA_run_wellMatched A hwm A.q0 0 [none] (by simp)
    have hq_eq : q'' = q' := congrArg Prod.fst (hrun'.unique hrun)
    subst hq_eq
    have h0 : (⟨min 0 m, by omega⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (by simp)
    rw [h0] at hdvpa
    rw [DVPA.mem_language]
    refine ⟨?_, ?_⟩
    · change A.final ((vcaToDVPA A).run (A.q0, ⟨0, Nat.zero_lt_succ m⟩) w [none]).1.1 = true
      rw [hdvpa]; exact hfin
    · change ((vcaToDVPA A).run (A.q0, ⟨0, Nat.zero_lt_succ m⟩) w [none]).2 = [none]
      rw [hdvpa]

/-! ### Transition monoid $\mathcal{M}$ and `vca_wls_iff_ls` (`longversion.tex:6781–6915`) -/

/-- The finite transition monoid $\mathcal{M} = [0, m] \times (Q^Q)^{[0, m]} \times (Q^Q)^{[0, m]}$
describing the context action of an $m$-VCA (`longversion.tex:6781`, with the corrected third
component $g_i \circ g'_{\min(i + j, m)}$ making multiplication associative and unital). -/
@[ext]
structure VCAMonoid (Q : Type*) (m : ℕ) where
  /-- Clamped context height delta $j = \min(\Delta(u), m) \in [0, m]$. -/
  delta : Fin (m + 1)
  /-- Forward state transition $f_i : Q \to Q$ on the left half $u$ starting at threshold $i$. -/
  fwd : Fin (m + 1) → Q → Q
  /-- Backward state transition $g_i : Q \to Q$ on the right half $v$ ending at threshold $i$. -/
  bwd : Fin (m + 1) → Q → Q

namespace VCAMonoid

variable {Q : Type*} {m : ℕ}

/-- Corrected associative monoid structure on `VCAMonoid Q m`. -/
instance instMonoid : Monoid (VCAMonoid Q m) where
  one := ⟨⟨0, Nat.zero_lt_succ m⟩, fun _ => id, fun _ => id⟩
  mul a b :=
    { delta := ⟨min (a.delta.val + b.delta.val) m, by omega⟩
      fwd := fun i q => b.fwd ⟨min (i.val + a.delta.val) m, by omega⟩ (a.fwd i q)
      bwd := fun i q => a.bwd i (b.bwd ⟨min (i.val + a.delta.val) m, by omega⟩ q) }
  mul_assoc a b c := by
    apply VCAMonoid.ext
    · apply Fin.ext
      change min (min (a.delta.val + b.delta.val) m + c.delta.val) m =
        min (a.delta.val + min (b.delta.val + c.delta.val) m) m
      omega
    · funext i q
      change c.fwd ⟨min (i.val + min (a.delta.val + b.delta.val) m) m, _⟩
          (b.fwd ⟨min (i.val + a.delta.val) m, _⟩ (a.fwd i q)) =
        c.fwd ⟨min (min (i.val + a.delta.val) m + b.delta.val) m, _⟩
          (b.fwd ⟨min (i.val + a.delta.val) m, _⟩ (a.fwd i q))
      congr 1; apply Fin.ext; dsimp only; omega
    · funext i q
      change a.bwd i (b.bwd ⟨min (i.val + a.delta.val) m, _⟩
          (c.bwd ⟨min (i.val + min (a.delta.val + b.delta.val) m) m, _⟩ q)) =
        a.bwd i (b.bwd ⟨min (i.val + a.delta.val) m, _⟩
          (c.bwd ⟨min (min (i.val + a.delta.val) m + b.delta.val) m, _⟩ q))
      congr 2; congr 1; apply Fin.ext; dsimp only; omega
  one_mul a := by
    apply VCAMonoid.ext
    · apply Fin.ext; change min (0 + a.delta.val) m = a.delta.val; have := a.delta.isLt; omega
    · funext i q
      change a.fwd ⟨min (i.val + 0) m, _⟩ q = a.fwd i q
      congr 1; apply Fin.ext; dsimp only; have := i.isLt; omega
    · funext i q
      change a.bwd ⟨min (i.val + 0) m, _⟩ q = a.bwd i q
      congr 1; apply Fin.ext; dsimp only; have := i.isLt; omega
  mul_one a := by
    apply VCAMonoid.ext
    · apply Fin.ext; change min (a.delta.val + 0) m = a.delta.val; have := a.delta.isLt; omega
    · funext i q; rfl
    · funext i q; rfl

/-- Finiteness of `VCAMonoid Q m` whenever `Q` is finite. -/
instance instFinite [Finite Q] : Finite (VCAMonoid Q m) :=
  Finite.of_injective (fun x : VCAMonoid Q m => (x.delta, x.fwd, x.bwd)) fun a b h => by
    have h1 : a.delta = b.delta := congrArg Prod.fst h
    have h2 : a.fwd = b.fwd := congrArg (fun p => p.2.1) h
    have h3 : a.bwd = b.bwd := congrArg (fun p => p.2.2) h
    exact VCAMonoid.ext h1 h2 h3

end VCAMonoid

private theorem context_left_prefix_nonneg {α : Type*} {V : VPAlphabet α} (c : Context V) :
    ∀ p r, c.left = p ++ r → 0 ≤ heightDelta V p := by
  intro p r hpr
  exact c.wellMatched.prefix_heightDelta_nonneg p (r ++ c.right)
    (by rw [← List.append_assoc, ← hpr])

private theorem context_right_prefix_nonneg {α : Type*} {V : VPAlphabet α} (c : Context V) :
    ∀ p r, c.right = p ++ r → 0 ≤ (c.delta.toNat : ℤ) + heightDelta V p := by
  intro p r hpr
  have h1 := c.wellMatched.prefix_heightDelta_nonneg (c.left ++ p) r
    (by rw [List.append_assoc, ← hpr])
  rw [heightDelta_append, ← Context.delta_eq] at h1
  have hnn : 0 ≤ c.delta := c.delta_nonneg
  have hto : (c.delta.toNat : ℤ) = c.delta := Int.toNat_of_nonneg hnn
  omega

/-- The monoid morphism $\zeta : \mathrm{Con}(\Sigma) \to \mathcal{M}$ of `longversion.tex:6784`. -/
def vcaMonoidHom {α Q : Type*} {V : VPAlphabet α} {m : ℕ} (A : VCA V m Q) :
    Context V →* VCAMonoid Q m where
  toFun c :=
    { delta := ⟨min c.delta.toNat m, by omega⟩
      fwd := fun i q => (A.exec q i.val c.left).1
      bwd := fun i q => (A.exec q (i.val + c.delta.toNat) c.right).1 }
  map_one' := by
    apply VCAMonoid.ext
    · apply Fin.ext; change min (1 : Context V).delta.toNat m = 0; simp [Context.delta_one]
    · funext i q
      change (A.exec q i.val (1 : Context V).left).1 = q; simp [VCA.exec]
    · funext i q
      change (A.exec q (i.val + (1 : Context V).delta.toNat) (1 : Context V).right).1 = q
      simp [VCA.exec]
  map_mul' c₁ c₂ := by
    have hd1_nn : 0 ≤ c₁.delta := c₁.delta_nonneg
    have hd2_nn : 0 ≤ c₂.delta := c₂.delta_nonneg
    have hd1_to : (c₁.delta.toNat : ℤ) = c₁.delta := Int.toNat_of_nonneg hd1_nn
    have hd2_to : (c₂.delta.toNat : ℤ) = c₂.delta := Int.toNat_of_nonneg hd2_nn
    have hdmul : (c₁ * c₂).delta.toNat = c₁.delta.toNat + c₂.delta.toNat := by
      have := Context.delta_mul c₁ c₂; omega
    apply VCAMonoid.ext
    · apply Fin.ext
      change min (c₁ * c₂).delta.toNat m = min (min c₁.delta.toNat m + min c₂.delta.toNat m) m
      rw [hdmul]; omega
    · funext i q
      change (A.exec q i.val (c₁.left ++ c₂.left)).1 = _
      have hnn1 : ∀ p r, c₁.left = p ++ r → 0 ≤ (i.val : ℤ) + heightDelta V p := fun p r h => by
        have := context_left_prefix_nonneg c₁ p r h; omega
      have hnn2 : ∀ p r, c₂.left = p ++ r →
          0 ≤ ((i.val + c₁.delta.toNat : ℕ) : ℤ) + heightDelta V p := fun p r h => by
        have := context_left_prefix_nonneg c₂ p r h; omega
      obtain ⟨hr1, hh1⟩ := VCA.run_exec (A := A) (q := q) (n := i.val) hnn1
      have h1_ht : (A.exec q i.val c₁.left).2 = i.val + c₁.delta.toNat := by
        rw [← Context.delta_eq] at hh1; omega
      obtain ⟨hr2, _⟩ := VCA.run_exec (A := A) (q := (A.exec q i.val c₁.left).1)
        (n := i.val + c₁.delta.toNat) hnn2
      have hnn12 : ∀ p r, c₁.left ++ c₂.left = p ++ r → 0 ≤ (i.val : ℤ) + heightDelta V p :=
        fun p r h => by
          have := context_left_prefix_nonneg (c₁ * c₂) p r h; omega
      obtain ⟨hr12, _⟩ := VCA.run_exec (A := A) (q := q) (n := i.val) hnn12
      have h1_pair : A.exec q i.val c₁.left =
          ((A.exec q i.val c₁.left).1, i.val + c₁.delta.toNat) := Prod.ext rfl h1_ht
      have hcomb := (h1_pair ▸ hr1).append hr2
      have heq_st : (A.exec q i.val (c₁.left ++ c₂.left)).1 =
          (A.exec (A.exec q i.val c₁.left).1 (i.val + c₁.delta.toNat) c₂.left).1 :=
        congrArg Prod.fst (hr12.unique hcomb)
      rw [heq_st]
      have hcongr := VCA.exec_fst_congr_min (A := A) (q := (A.exec q i.val c₁.left).1)
        (n₁ := i.val + c₁.delta.toNat) (n₂ := min (i.val + min c₁.delta.toNat m) m) (offset := 0)
        (w := c₂.left) (by omega) (fun p r h => by
          simpa using context_left_prefix_nonneg c₂ p r h)
      change (A.exec (A.exec q i.val c₁.left).1 (i.val + c₁.delta.toNat) c₂.left).1 =
        (A.exec (A.exec q i.val c₁.left).1 (min (i.val + min c₁.delta.toNat m) m) c₂.left).1
      simpa only [Nat.add_zero] using hcongr
    · funext i q
      change (A.exec q (i.val + (c₁ * c₂).delta.toNat) (c₂.right ++ c₁.right)).1 =
        (A.exec (A.exec q (min (i.val + min c₁.delta.toNat m) m + c₂.delta.toNat) c₂.right).1
          (i.val + c₁.delta.toNat) c₁.right).1
      rw [hdmul]
      have hnn2 : ∀ p r, c₂.right = p ++ r →
          0 ≤ ((i.val + c₁.delta.toNat + c₂.delta.toNat : ℕ) : ℤ) + heightDelta V p :=
        fun p r h => by
          have := context_right_prefix_nonneg c₂ p r h; omega
      have hnn1 : ∀ p r, c₁.right = p ++ r →
          0 ≤ ((i.val + c₁.delta.toNat : ℕ) : ℤ) + heightDelta V p :=
        fun p r h => by
          have := context_right_prefix_nonneg c₁ p r h; omega
      have hnn21 : ∀ p r, c₂.right ++ c₁.right = p ++ r →
          0 ≤ ((i.val + c₁.delta.toNat + c₂.delta.toNat : ℕ) : ℤ) + heightDelta V p :=
        fun p r h => by
          have := context_right_prefix_nonneg (c₁ * c₂) p r h
          rw [hdmul] at this; omega
      obtain ⟨hr2, hh2⟩ := VCA.run_exec (A := A) (q := q)
        (n := i.val + c₁.delta.toNat + c₂.delta.toNat) hnn2
      have h2_ht : (A.exec q (i.val + c₁.delta.toNat + c₂.delta.toNat) c₂.right).2 =
          i.val + c₁.delta.toNat := by
        have h0 := c₂.wellMatched.heightDelta_eq_zero
        rw [heightDelta_append, ← Context.delta_eq] at h0
        omega
      obtain ⟨hr1, _⟩ := VCA.run_exec (A := A)
        (q := (A.exec q (i.val + c₁.delta.toNat + c₂.delta.toNat) c₂.right).1)
        (n := i.val + c₁.delta.toNat) hnn1
      obtain ⟨hr21, _⟩ := VCA.run_exec (A := A) (q := q)
        (n := i.val + c₁.delta.toNat + c₂.delta.toNat) hnn21
      have h2_pair : A.exec q (i.val + c₁.delta.toNat + c₂.delta.toNat) c₂.right =
          ((A.exec q (i.val + c₁.delta.toNat + c₂.delta.toNat) c₂.right).1,
            i.val + c₁.delta.toNat) := Prod.ext rfl h2_ht
      have hcomb := (h2_pair ▸ hr2).append hr1
      have heq_st : (A.exec q (i.val + c₁.delta.toNat + c₂.delta.toNat) (c₂.right ++ c₁.right)).1 =
          (A.exec (A.exec q (i.val + c₁.delta.toNat + c₂.delta.toNat) c₂.right).1
            (i.val + c₁.delta.toNat) c₁.right).1 :=
        congrArg Prod.fst (hr21.unique hcomb)
      rw [← Nat.add_assoc, heq_st]
      have hcongr := VCA.exec_fst_congr_min (A := A) (q := q)
        (n₁ := i.val + c₁.delta.toNat) (n₂ := min (i.val + min c₁.delta.toNat m) m)
        (offset := c₂.delta.toNat) (w := c₂.right) (by omega) (context_right_prefix_nonneg c₂)
      simp only [hcongr]

/-- Point 3 (`longversion.tex:6868`): equal `vcaMonoidHom` images imply equal syntactic context
elements in `syntacticExtAlgebra V A.language`. -/
private theorem vca_syntacticHom_eq_of_monoidHom_eq {α Q : Type*} {V : VPAlphabet α} {m : ℕ}
    (A : VCA V m Q) {c₁ c₂ : Context V} (hζ : vcaMonoidHom A c₁ = vcaMonoidHom A c₂) :
    (syntacticHom V A.language).toFunO c₁ = (syntacticHom V A.language).toFunO c₂ := by
  rw [← contextEquiv_iff_syntacticHom_eq]
  intro χ w
  -- Compare final state of `A.exec A.q0 0 ((χ * c).apply w).val` via `vcaMonoidHom A (χ * c)`.
  have hmem_iff : ∀ c : Context V,
      ((χ * c).apply w).val ∈ A.language ↔
        A.final ((vcaMonoidHom A (χ * c)).bwd ⟨0, Nat.zero_lt_succ m⟩
          ((A.exec ((vcaMonoidHom A (χ * c)).fwd ⟨0, Nat.zero_lt_succ m⟩ A.q0)
            (vcaMonoidHom A (χ * c)).delta.val w.val).1)) = true := by
    intro c
    let C := χ * c
    have hdC_to : (C.delta.toNat : ℤ) = C.delta := Int.toNat_of_nonneg C.delta_nonneg
    have hwm : WellMatched V (C.apply w).val := (C.apply w).prop
    have hnnL : ∀ p r, C.left = p ++ r → 0 ≤ (0 : ℤ) + heightDelta V p := fun p r h => by
      simpa using context_left_prefix_nonneg C p r h
    have hnnW : ∀ p r, w.val = p ++ r → 0 ≤ (C.delta.toNat : ℤ) + heightDelta V p := fun p r h => by
      have := w.prop.prefix_heightDelta_nonneg p r h; omega
    have hnnR : ∀ p r, C.right = p ++ r → 0 ≤ (C.delta.toNat : ℤ) + heightDelta V p :=
      context_right_prefix_nonneg C
    obtain ⟨hrL, hhL⟩ := VCA.run_exec (A := A) (q := A.q0) (n := 0) hnnL
    have hL_ht : (A.exec A.q0 0 C.left).2 = C.delta.toNat := by
      rw [← Context.delta_eq] at hhL; omega
    let qL := (A.exec A.q0 0 C.left).1
    obtain ⟨hrW, hhW⟩ := VCA.run_exec (A := A) (q := qL) (n := C.delta.toNat) hnnW
    have hW_ht : (A.exec qL C.delta.toNat w.val).2 = C.delta.toNat := by
      rw [w.prop.heightDelta_eq_zero] at hhW; omega
    let qW := (A.exec qL C.delta.toNat w.val).1
    obtain ⟨hrR, hhR⟩ := VCA.run_exec (A := A) (q := qW) (n := C.delta.toNat) hnnR
    have hR_ht : (A.exec qW C.delta.toNat C.right).2 = 0 := by
      have h0 := C.wellMatched.heightDelta_eq_zero
      rw [heightDelta_append, ← Context.delta_eq] at h0; omega
    let qF := (A.exec qW C.delta.toNat C.right).1
    have hL_pair : A.exec A.q0 0 C.left = (qL, C.delta.toNat) := Prod.ext rfl hL_ht
    have hW_pair : A.exec qL C.delta.toNat w.val = (qW, C.delta.toNat) := Prod.ext rfl hW_ht
    have hR_pair : A.exec qW C.delta.toNat C.right = (qF, 0) := Prod.ext rfl hR_ht
    have hfull_run : A.Run (C.apply w).val (A.q0, 0) (qF, 0) := by
      rw [Context.apply_val, List.append_assoc]
      exact (hL_pair ▸ hrL).append ((hW_pair ▸ hrW).append (hR_pair ▸ hrR))
    have hcongrW : qW = (A.exec qL (min C.delta.toNat m) w.val).1 := by
      have h := VCA.exec_fst_congr_min (A := A) (q := qL) (n₁ := C.delta.toNat)
        (n₂ := min C.delta.toNat m) (offset := 0) (w := w.val) (by omega)
        (fun p r hr => by simpa using w.prop.prefix_heightDelta_nonneg p r hr)
      simpa only [Nat.add_zero] using h
    have hqF_eq : qF = (vcaMonoidHom A C).bwd ⟨0, Nat.zero_lt_succ m⟩
        (A.exec ((vcaMonoidHom A C).fwd ⟨0, Nat.zero_lt_succ m⟩ A.q0)
          (vcaMonoidHom A C).delta.val w.val).1 := by
      dsimp only [qF, qL, vcaMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk]
      simp only [Nat.zero_add, hcongrW]
      rfl
    rw [VCA.mem_language]
    constructor
    · rintro ⟨_, q', hfin, hrun_opt⟩
      have hrun' := (A.run_eq_some_iff_Run (C.apply w).val (A.q0, 0) (q', 0)).mp hrun_opt
      have hqq : qF = q' := congrArg Prod.fst (hfull_run.unique hrun')
      rw [← hqF_eq, hqq]; exact hfin
    · intro hfin
      exact ⟨hwm, qF, hqF_eq.symm ▸ hfin,
        (A.run_eq_some_iff_Run (C.apply w).val (A.q0, 0) (qF, 0)).mpr hfull_run⟩
  rw [hmem_iff c₁, hmem_iff c₂, map_mul, map_mul, hζ]

/-- Key structural theorem of Section 5.5 (`longversion.tex:6764–6915`): for any $m$-VCA `A` with
finite state set `Q`, weak length-synchronicity and length-synchronicity coincide for `A.language`.
-/
theorem vca_wls_iff_ls {α Q : Type*} [Finite Q] {V : VPAlphabet α} {m : ℕ} (A : VCA V m Q) :
    IsWeaklyLengthSynchronousVPL V A.language ↔ IsLengthSynchronousVPL V A.language := by
  refine ⟨?_, fun hls => hls.weakly⟩
  intro hwls
  by_contra hnls
  rw [isLengthSynchronousVPL_iff_expanded] at hnls
  push Not at hnls
  obtain ⟨e, he_reach, he_idem, c₁, hc₁, c₂, hc₂, hd₁, hd₂, hne_rat⟩ := hnls
  -- Equalize height deltas via `c₁ ^ d₂` and `c₂ ^ d₁`.
  let d₁ := c₁.delta.toNat
  let d₂ := c₂.delta.toNat
  have hd₁_pos : 0 < d₁ := by dsimp only [d₁]; omega
  have hd₂_pos : 0 < d₂ := by dsimp only [d₂]; omega
  have hpowL : ∀ (c : Context V) (k : ℕ), (c ^ k).left.length = k * c.left.length := by
    intro c k; induction k with
    | zero => simp [Context.one_left]
    | succ k ih => rw [pow_succ, Context.mul_left, List.length_append, ih]; ring
  have hpowR : ∀ (c : Context V) (k : ℕ), (c ^ k).right.length = k * c.right.length := by
    intro c k; induction k with
    | zero => simp [Context.one_right]
    | succ k ih => rw [pow_succ, Context.mul_right, List.length_append, ih]; ring
  have hpowD : ∀ (c : Context V) (k : ℕ), (c ^ k).delta = (k : ℤ) * c.delta := by
    intro c k; induction k with
    | zero => simp [Context.delta_one]
    | succ k ih => rw [pow_succ, Context.delta_mul, ih]; push_cast; ring
  have he_pow : ∀ k : ℕ, 0 < k → e ^ k = e := fun k hk => by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k => rw [pow_succ, ih (Nat.succ_pos k), he_idem]
  let u₁ : Context V := c₁ ^ d₂
  let u₂ : Context V := c₂ ^ d₁
  have hu₁_map : (syntacticHom V A.language).toFunO u₁ = e := by
    rw [map_pow, hc₁, he_pow d₂ hd₂_pos]
  have hu₂_map : (syntacticHom V A.language).toFunO u₂ = e := by
    rw [map_pow, hc₂, he_pow d₁ hd₁_pos]
  have hu_deq : u₁.delta = u₂.delta := by
    rw [hpowD, hpowD, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; ring
  have hu₁_dpos : 0 < u₁.delta := by
    rw [hpowD]; exact mul_pos (Int.natCast_pos.mpr hd₂_pos) hd₁
  have hu_ne : u₁.left.length * u₂.right.length ≠ u₂.left.length * u₁.right.length := by
    rw [hpowL, hpowR, hpowL, hpowR]
    intro heq; apply hne_rat
    have hprod_pos : 0 < d₁ * d₂ := Nat.mul_pos hd₁_pos hd₂_pos
    have : (d₁ * d₂) * (c₁.left.length * c₂.right.length) =
        (d₁ * d₂) * (c₂.left.length * c₁.right.length) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hprod_pos this
  -- Build `x_ctx = (u₁^(2ω) * u₂^ω)^ω` and `x'_ctx = (u₁^ω * u₂^(2ω))^ω` in `VCAMonoid Q m`.
  let ω := monoidOmega (VCAMonoid Q m)
  have hω : 0 < ω := monoidOmega_pos (VCAMonoid Q m)
  let cx : Context V := (u₁ ^ (2 * ω) * u₂ ^ ω) ^ ω
  let cx' : Context V := (u₁ ^ ω * u₂ ^ (2 * ω)) ^ ω
  have hζ_idem : ∀ a : VCAMonoid Q m, a ^ (2 * ω) = a ^ ω := fun a => by
    rw [show 2 * ω = ω + ω by omega, pow_add, pow_monoidOmega_mul_self]
  have hζ_eq : vcaMonoidHom A cx = vcaMonoidHom A cx' := by
    simp only [cx, cx', map_pow, map_mul, hζ_idem]
  have hcx_deq : cx.delta = cx'.delta := by
    simp only [cx, cx', hpowD, Context.delta_mul, hu_deq]; ring
  have hcx_dpos : 0 < cx.delta := by
    simp only [cx, hpowD, Context.delta_mul, hu_deq]
    have hωZ : (0 : ℤ) < ω := Int.natCast_pos.mpr hω
    have h2ω : (0 : ℤ) < ↑(2 * ω) := by push_cast; omega
    have hu₂_dpos : 0 < u₂.delta := hu_deq ▸ hu₁_dpos
    exact mul_pos hωZ (add_pos (mul_pos h2ω hu₂_dpos) (mul_pos hωZ hu₂_dpos))
  have hcx_map : (syntacticHom V A.language).toFunO cx = e := by
    simp only [cx, map_pow, map_mul, hu₁_map, hu₂_map,
      he_pow (2 * ω) (by omega), he_pow ω hω, he_idem]
  -- Cross-paired contexts `(cx.left, cx'.right)` and `(cx'.left, cx.right)` share the same `ζ`!
  let c12 : Context V := ⟨cx.left, cx'.right, wellMatched_cross_context hcx_deq⟩
  let c21 : Context V := ⟨cx'.left, cx.right, wellMatched_cross_context hcx_deq.symm⟩
  have hζ_c12 : vcaMonoidHom A c12 = vcaMonoidHom A cx := by
    have hd_to : c12.delta.toNat = cx.delta.toNat := by
      have : c12.delta = cx.delta := by simp [c12, Context.delta_eq]
      rw [this]
    have hd'_to : cx'.delta.toNat = cx.delta.toNat := congrArg Int.toNat hcx_deq.symm
    apply VCAMonoid.ext
    · exact Fin.ext (by dsimp only [vcaMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk]; rw [hd_to])
    · funext i q; rfl
    · funext i q
      have hbwd := congrArg (fun x => x.bwd i q) hζ_eq
      dsimp only [vcaMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk] at hbwd ⊢
      rw [hd_to]
      rw [hd'_to] at hbwd
      exact hbwd.symm
  have hζ_c21 : vcaMonoidHom A c21 = vcaMonoidHom A cx := by
    have hd_to : c21.delta.toNat = cx.delta.toNat := by
      have : c21.delta = cx'.delta := by simp [c21, Context.delta_eq]
      rw [this, hcx_deq]
    have hd'_to : cx'.delta.toNat = cx.delta.toNat := congrArg Int.toNat hcx_deq.symm
    apply VCAMonoid.ext
    · exact Fin.ext (by dsimp only [vcaMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk]; rw [hd_to])
    · funext i q
      have hfwd := congrArg (fun x => x.fwd i q) hζ_eq
      dsimp only [vcaMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk] at hfwd ⊢
      exact hfwd.symm
    · funext i q
      dsimp only [vcaMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hd_to]
  have hc12_map : (syntacticHom V A.language).toFunO c12 = e :=
    (vca_syntacticHom_eq_of_monoidHom_eq A hζ_c12).trans hcx_map
  have hc21_map : (syntacticHom V A.language).toFunO c21 = e :=
    (vca_syntacticHom_eq_of_monoidHom_eq A hζ_c21).trans hcx_map
  have hc12_dpos : 0 < c12.delta := by
    have : c12.delta = cx.delta := by simp [c12, Context.delta_eq]
    rw [this]; exact hcx_dpos
  have hc21_dpos : 0 < c21.delta := by
    have : c21.delta = cx'.delta := by simp [c21, Context.delta_eq]
    rw [this, ← hcx_deq]; exact hcx_dpos
  by_cases hL : u₁.left.length = u₂.left.length
  · have hR_ne : u₁.right.length ≠ u₂.right.length := fun hR => hu_ne (by rw [hL, hR])
    have hR_eq := (hwls e he_reach he_idem cx hcx_map c12 hc12_map hcx_dpos hc12_dpos).1 rfl
    simp only [c12, cx, cx', hpowR, Context.mul_right, List.length_append] at hR_eq
    have hω2 : 0 < ω * ω := Nat.mul_pos hω hω
    have : (ω * ω) * (u₂.right.length + 2 * u₁.right.length) =
        (ω * ω) * (2 * u₂.right.length + u₁.right.length) := by linarith
    have hcancel := Nat.eq_of_mul_eq_mul_left hω2 this
    omega
  · have hL_eq := (hwls e he_reach he_idem cx hcx_map c21 hc21_map hcx_dpos hc21_dpos).2 rfl
    simp only [c21, cx, cx', hpowL, Context.mul_left, List.length_append] at hL_eq
    have hω2 : 0 < ω * ω := Nat.mul_pos hω hω
    have : (ω * ω) * (2 * u₁.left.length + u₂.left.length) =
        (ω * ω) * (u₁.left.length + 2 * u₂.left.length) := by linarith
    have hcancel := Nat.eq_of_mul_eq_mul_left hω2 this
    omega

/-! ### Corollary `corollary OCA`: $\mathsf{AC}^0$ / $\mathsf{MOD}_m$ dichotomy for $m$-VCAs -/

/-- Output datatype of the $m$-VCA classification algorithm `classifyVCA` (Corollary
`corollary OCA`, `longversion.tex:855`). -/
inductive VCAClassification : Type
  /-- $L(A) \in \mathsf{AC}^0$. -/
  | inAC0
  /-- $m \ge 2$ with $\mathsf{MOD}_m \le_{\mathrm{cd}} L(A)$
  (hence $L(A) \notin \mathsf{AC}^0$). -/
  | modHard (m : ℕ)
  deriving DecidableEq, Repr

/-- Computable algorithm of Corollary `corollary OCA` (`longversion.tex:855`): given an $m$-VCA `A`,
translates it to `vcaToDVPA A` and outputs `.inAC0` or `.modHard d` with $d \ge 2$. -/
def classifyVCA {α Q : Type} [FinEnum α] [DecidableEq α] [FinEnum Q]
    {V : VPAlphabet α} {m : ℕ} (A : VCA V m Q) : VCAClassification :=
  let : FinEnum (Option (Fin (m + 1))) := finEnumOption
  let D := vcaToDVPA A
  let f := computedSyntacticHom D
  let Fb := computedSyntacticAccept D
  if !decideWeaklyLengthSynchronous f Fb then
    .modHard 2
  else
    match computeModPrime D with
    | some d => .modHard d
    | none => .inAC0

private theorem classifyVCA_cases {α Q : Type} [FinEnum α] [DecidableEq α] [FinEnum Q]
    {V : VPAlphabet α} {m : ℕ} (A : VCA V m Q) (Eα : AlphabetEncoding α) :
    (classifyVCA A = .inAC0 ∧ IsLengthSynchronousVPL V A.language ∧
      IsQuasiAperiodicVPL V A.language ∧ InAC0 Eα A.language) ∨
    (∃ d : ℕ, classifyVCA A = .modHard d ∧ 2 ≤ d ∧
      CDReduces boolEncoding Eα (modLang d) A.language ∧ ¬ InAC0 Eα A.language ∧
      (¬ IsWeaklyLengthSynchronousVPL V A.language ∨ ¬ IsQuasiAperiodicVPL V A.language)) := by
  let : FinEnum (Option (Fin (m + 1))) := finEnumOption
  have : Finite α := Finite.of_fintype α
  have : Finite Q := Finite.of_fintype Q
  let D := vcaToDVPA A
  have hlang : D.language = A.language := vcaToDVPA_language A
  have hvpl : IsVPL V A.language :=
    ⟨Q × Fin (m + 1), Option (Fin (m + 1)), inferInstance, inferInstance, inferInstance,
      inferInstance, D, hlang⟩
  have hdef : classifyVCA A =
      if !decideWeaklyLengthSynchronous (computedSyntacticHom D) (computedSyntacticAccept D) then
        VCAClassification.modHard 2
      else match computeModPrime D with | some d => .modHard d | none => .inAC0 := rfl
  cases hwls_b : decideWeaklyLengthSynchronous (computedSyntacticHom D)
      (computedSyntacticAccept D) with
  | false =>
    rw [hwls_b] at hdef
    simp only [Bool.not_false, ↓reduceIte] at hdef
    have hnot_wls : ¬ IsWeaklyLengthSynchronousVPL V A.language := by
      intro hwls
      have h1 := (computedSyntactic_wls_iff D).mpr (hlang.symm ▸ hwls)
      have h2 := (decideWeaklyLengthSynchronous_iff _ _).mpr h1
      rw [hwls_b] at h2; cases h2
    have hprop := prop_not_wls Eα (fun _ hw => hvpl.wellMatched hw) hnot_wls
    exact Or.inr ⟨2, hdef, le_rfl, hprop.2.1 2 le_rfl, hprop.2.2, Or.inl hnot_wls⟩
  | true =>
    rw [hwls_b] at hdef
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdef
    have hwls : IsWeaklyLengthSynchronousVPL V A.language := by
      have := (computedSyntactic_wls_iff D).mp ((decideWeaklyLengthSynchronous_iff _ _).mp hwls_b)
      rwa [hlang] at this
    cases hmod : computeModPrime D with
    | some d =>
      rw [hmod] at hdef
      have hspec := (computeModPrime_spec D Eα).2 d hmod
      rw [hlang] at hspec
      have hnot_qa : ¬ IsQuasiAperiodicVPL V A.language := by
        intro hqa
        have h1 := (computeModPrime_spec D Eα).1.mpr (hlang.symm ▸ hqa)
        rw [hmod] at h1; cases h1
      exact Or.inr ⟨d, hdef, hspec.1, hspec.2.2.1, hspec.2.2.2, Or.inr hnot_qa⟩
    | none =>
      rw [hmod] at hdef
      have hqa : IsQuasiAperiodicVPL V A.language := by
        have := (computeModPrime_spec D Eα).1.mp hmod
        rwa [hlang] at this
      have hls : IsLengthSynchronousVPL V A.language := (vca_wls_iff_ls A).mp hwls
      exact Or.inl ⟨hdef, hls, hqa, lengthSynchronous_and_quasiAperiodic_inAC0 Eα hvpl hls hqa⟩

/-- **Corollary `corollary OCA`** (`longversion.tex:855`): for every $m$-VCA `A` and every alphabet
encoding `Eα`, `classifyVCA A` correctly outputs either that $L(A) \in \mathsf{AC}^0$ or some
$d \ge 2$ with $\mathsf{MOD}_d \le_{\mathrm{cd}} L(A)$ (implying $L(A) \notin \mathsf{AC}^0$). -/
theorem corollary_OCA {α Q : Type} [FinEnum α] [DecidableEq α] [FinEnum Q]
    {V : VPAlphabet α} {m : ℕ} (A : VCA V m Q) (Eα : AlphabetEncoding α) :
    (classifyVCA A = .inAC0 → InAC0 Eα A.language) ∧
    (∀ d : ℕ, classifyVCA A = .modHard d →
      2 ≤ d ∧ CDReduces boolEncoding Eα (modLang d) A.language ∧ ¬ InAC0 Eα A.language) := by
  rcases classifyVCA_cases A Eα with ⟨heq, _, _, hac0⟩ | ⟨d, heq, hd, hred, hnot, _⟩
  · rw [heq]; exact ⟨fun _ => hac0, fun _ h => by cases h⟩
  · rw [heq]; exact ⟨(fun h => by cases h), fun d' hd' => by cases hd'; exact ⟨hd, hred, hnot⟩⟩

/-- Exact algebraic characterization of the `.inAC0` branch of `classifyVCA`. -/
theorem classifyVCA_eq_inAC0_iff {α Q : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] {V : VPAlphabet α} {m : ℕ} (A : VCA V m Q) :
    classifyVCA A = .inAC0 ↔
      IsLengthSynchronousVPL V A.language ∧ IsQuasiAperiodicVPL V A.language := by
  rcases classifyVCA_cases A (canonicalEncoding α) with
    ⟨heq, hls, hqa, _⟩ | ⟨d, heq, _, _, _, hbad⟩
  · exact ⟨fun _ => ⟨hls, hqa⟩, fun _ => heq⟩
  · rw [heq]
    refine ⟨fun h => (by cases h), fun ⟨hls, hqa⟩ => ?_⟩
    exact hbad.elim (fun h => absurd hls.weakly h) (fun h => absurd hqa h)

/-- Exact algebraic characterization of the `.modHard` branch of `classifyVCA`. -/
theorem classifyVCA_isModHard_iff {α Q : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] {V : VPAlphabet α} {m : ℕ} (A : VCA V m Q) :
    (∃ d : ℕ, classifyVCA A = .modHard d) ↔
      ¬ IsWeaklyLengthSynchronousVPL V A.language ∨ ¬ IsQuasiAperiodicVPL V A.language := by
  rcases classifyVCA_cases A (canonicalEncoding α) with
    ⟨heq, hls, hqa, _⟩ | ⟨d, heq, _, _, _, hbad⟩
  · rw [heq]
    refine ⟨fun ⟨_, h⟩ => (by cases h), fun h => ?_⟩
    exact h.elim (fun hn => absurd hls.weakly hn) (fun hn => absurd hqa hn)
  · exact ⟨fun _ => hbad, fun _ => ⟨d, heq⟩⟩

end Papers.arxiv_2302_13116
