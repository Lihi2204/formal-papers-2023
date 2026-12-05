module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eben Blaisdell, Max I. Kanovich, Stepan L.
   Kuznetsov, Elaine Pimentel, Andre Scedrov, "Explorations in Subexponential non-associative
   non-commutative Linear Logic (extended version)", arXiv:2307.03059 (v1),
   https://arxiv.org/abs/2307.03059v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03059.Completeness
public import Papers.arxiv_2307_03059.AdditiveZero

/-!
# Associativity Incompleteness of $\mathsf{acLL}_\Sigma$ and Zero-Extension Bridge

Formalization of the associativity incompleteness phenomenon separating the two-rule
intuitionistic subexponential system $\mathsf{acLL}_\Sigma$ from the classical target
$\mathsf{CacLL}_\Sigma$ and the six-rule intuitionistic system $\mathsf{acLL}^+_\Sigma$, together
with the syntactic and proof-theoretic bridge from $\mathsf{IntForm}$ into $\mathsf{IntFormZero}$,
from Eben Blaisdell, Max I. Kanovich, Stepan L. Kuznetsov, Elaine Pimentel, and Andre Scedrov,
*"Explorations in Subexponential non-associative non-commutative Linear Logic (extended version)"*
(`arXiv:2307.03059v1`). Proven under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_03059.assocForwardFormula`,
  `Papers.arxiv_2307_03059.assocForward_provable_acll`,
  `Papers.arxiv_2307_03059.assocForward_translation_provable_cacll`,
  `Papers.arxiv_2307_03059.assocForward_not_provable_acllPlus`: analysis of the forward
  right-associativity formula $((a \otimes b) \otimes {!^{\ell} c}) \to
  (a \otimes (b \otimes {!^{\ell} c}))$, proving cut-free derivability in $\mathsf{acLL}_\Sigma$
  and $\mathsf{CacLL}_\Sigma$ when $\mathsf{A2} \in f(\ell)$ and unprovability in
  $\mathsf{acLL}^+_\Sigma$ (even with `cut`) when $\forall i,\, f(i) \subseteq \{\mathsf{A1}\}$.
- `Papers.arxiv_2307_03059.assocConverseFormula`,
  `Papers.arxiv_2307_03059.assocConverse_provable_acllPlus`,
  `Papers.arxiv_2307_03059.assocConverse_translation_provable_cacll`,
  `Papers.arxiv_2307_03059.assocConverse_not_provable_acll`,
  `Papers.arxiv_2307_03059.acll_incomplete_assocConverse`: the $(\mathsf{A2})$-converse formula
  $(a \otimes (b \otimes {!^{\ell} c})) \to ((a \otimes b) \otimes {!^{\ell} c})$, cut-free
  provable in $\mathsf{acLL}^+_\Sigma$ (via `bangA1R`) and after translation in
  $\mathsf{CacLL}_\Sigma$ (via `questA1`) whenever $\mathsf{A1} \in f(\ell)$, yet unprovable in
  $\mathsf{acLL}_\Sigma$ (even with `cut`) for every signature with
  $\forall i,\, f(i) \subseteq \{\mathsf{A1}, \mathsf{A2}\}$.
- `Papers.arxiv_2307_03059.assocLeftForwardFormula`,
  `Papers.arxiv_2307_03059.assocLeftConverseFormula`,
  `Papers.arxiv_2307_03059.assocLeftConverse_provable_acllPlus`,
  `Papers.arxiv_2307_03059.assocLeftConverse_translation_provable_cacll`,
  `Papers.arxiv_2307_03059.assocLeftConverse_not_provable_acll`,
  `Papers.arxiv_2307_03059.acll_incomplete_with_assoc`: symmetric $(\mathsf{A1})$-converse
  analysis and combined incompleteness of $\mathsf{acLL}_\Sigma$ whenever any label in an
  associativity-only signature licenses $\mathsf{A1}$ or $\mathsf{A2}$.
- `Papers.arxiv_2307_03059.IntForm.toZero`,
  `Papers.arxiv_2307_03059.translatedSequentZero_map_toZero`,
  `Papers.arxiv_2307_03059.AllBangAxZero_map_toZero_iff`,
  `Papers.arxiv_2307_03059.upsetIntZero_map_toZero_map_ntrans`,
  `Papers.arxiv_2307_03059.acllPlusCutFree_translatedSequentZero_provable`,
  `Papers.arxiv_2307_03059.acllPlus_translatedSequentZero_provable`: syntactic, subexponential,
  and classical-translation compatibility connecting `IntForm` and `IntFormZero`.

## Source correspondence

- Section 3.1 (`Incompleteness with Associativity`, lines 1333–1353): `assocForwardFormula`,
  `assocForward_provable_acll`, `assocForward_translation_provable_cacll`,
  `assocForward_not_provable_acllPlus`, `assocConverseFormula`,
  `assocConverse_provable_acllPlus`, `assocConverse_translation_provable_cacll`,
  `assocConverse_not_provable_acll`, `acll_incomplete_assocConverse`,
  `assocLeftConverseFormula`, `acll_incomplete_with_assoc`.
- Section 3.2 (Definition 7, $\mathsf{acLL}^+_\Sigma$) & Section 3.3 (`Incompleteness with
  Additive Constants`): `IntForm.toZero`, `translatedSequentZero_map_toZero`,
  `AllBangAxZero_map_toZero_iff`, `upsetIntZero_map_toZero_map_ntrans`,
  `acllPlusCutFree_translatedSequentZero_provable`, `acllPlus_translatedSequentZero_provable`.

## Formalization Notes

- In Section 3.1 (`classical-AMSLO23-arxiv.tex`, lines 1335–1351, `arXiv:2307.03059v1`), line 1336
  displays $((a \otimes b) \otimes {!^a c}) \to (a \otimes (b \otimes {!^a c}))$ as encoding the
  converse to rule $(\mathsf{A2})$ of $\mathsf{acLL}$, and line 1343 labels the inference from
  $\Rightarrow ((\bar{b}, (\bar{a}, G)), {?^a \bar{c}})$ to
  $\Rightarrow (((\bar{b}, \bar{a}), G), {?^a \bar{c}})$ (with $G = a \otimes (b \otimes {!^a c})$)
  as $({?\mathsf{A1}})$. Under the system definitions in Figure 2 (`fig:CacLL`) and Section 3.2,
  rule $(\mathsf{A2})$ of $\mathsf{acLL}$ (`AcLLCutFree.bangA2`) already derives
  $((\Delta_1, \Delta_2), {!^{a_2} \Delta_3}) \Rightarrow G$ from
  $(\Delta_1, (\Delta_2, {!^{a_2} \Delta_3})) \Rightarrow G$, while reassociating
  $((\Delta_1, (\Delta_2, \Delta_3)), {?^{a_2} \Gamma})$ to
  $(((\Delta_1, \Delta_2), \Delta_3), {?^{a_2} \Gamma})$ in $\mathsf{CacLL}$ is rule
  $({?\mathsf{A2}})$ rather than $({?\mathsf{A1}})$. Consequently, when $\mathsf{A2} \in f(a)$ the
  displayed formula `assocForwardFormula` is cut-free provable in $\mathsf{acLL}_\Sigma$
  (`assocForward_provable_acll`), whereas when $\forall i,\, f(i) \subseteq \{\mathsf{A1}\}$ it is
  unprovable even in $\mathsf{acLL}^+_\Sigma$ (`assocForward_not_provable_acllPlus`). Reversing
  the implication to the actual $(\mathsf{A2})$-converse
  $(a \otimes (b \otimes {!^a c})) \to ((a \otimes b) \otimes {!^a c})$ (`assocConverseFormula`)
  matches the $({?\mathsf{A1}})$ classical proof structure in lines 1340–1351: when
  $\mathsf{A1} \in f(a)$, its classical translation is cut-free provable via `questA1`
  (`assocConverse_translation_provable_cacll`) and `assocConverseFormula` is cut-free provable in
  $\mathsf{acLL}^+_\Sigma$ via `bangA1R` (`assocConverse_provable_acllPlus`), while remaining
  unprovable in $\mathsf{acLL}_\Sigma$ even with `cut` and even when
  $f(a) = \{\mathsf{A1}, \mathsf{A2}\}$ (`assocConverse_not_provable_acll`).
-/

public section

namespace Papers.arxiv_2307_03059

/-! ### Subexponential Associativity Test Formulas and Explicit Derivations -/

section AssocFormulas

variable {I At : Type*}

/-- Forward right-associativity formula
$((a \otimes b) \otimes {!^{\ell} c}) \to (a \otimes (b \otimes {!^{\ell} c}))$, corresponding to
the direct implication licensed by rule `bangA2` in $\mathsf{acLL}_\Sigma$. -/
def assocForwardFormula (lbl : I) (a b c : IntForm I At) : IntForm I At :=
  .impR (.tensor (.tensor a b) (.bang lbl c)) (.tensor a (.tensor b (.bang lbl c)))

theorem assocForwardFormula_def (lbl : I) (a b c : IntForm I At) :
    assocForwardFormula lbl a b c =
      .impR (.tensor (.tensor a b) (.bang lbl c)) (.tensor a (.tensor b (.bang lbl c))) := by rfl

/-- Converse right-associativity formula
$(a \otimes (b \otimes {!^{\ell} c})) \to ((a \otimes b) \otimes {!^{\ell} c})$, encoding the
converse to rule `bangA2` of $\mathsf{acLL}_\Sigma$ (and licensed by `bangA1R` in
$\mathsf{acLL}^+_\Sigma$ when $\mathsf{A1} \in f(\ell)$). -/
def assocConverseFormula (lbl : I) (a b c : IntForm I At) : IntForm I At :=
  .impR (.tensor a (.tensor b (.bang lbl c))) (.tensor (.tensor a b) (.bang lbl c))

theorem assocConverseFormula_def (lbl : I) (a b c : IntForm I At) :
    assocConverseFormula lbl a b c =
      .impR (.tensor a (.tensor b (.bang lbl c))) (.tensor (.tensor a b) (.bang lbl c)) := by rfl

/-- Forward left-associativity formula
$({!^{\ell} c} \otimes (a \otimes b)) \to (({!^{\ell} c} \otimes a) \otimes b)$, corresponding to
the direct implication licensed by rule `bangA1` in $\mathsf{acLL}_\Sigma$. -/
def assocLeftForwardFormula (lbl : I) (a b c : IntForm I At) : IntForm I At :=
  .impR (.tensor (.bang lbl c) (.tensor a b)) (.tensor (.tensor (.bang lbl c) a) b)

theorem assocLeftForwardFormula_def (lbl : I) (a b c : IntForm I At) :
    assocLeftForwardFormula lbl a b c =
      .impR (.tensor (.bang lbl c) (.tensor a b)) (.tensor (.tensor (.bang lbl c) a) b) := by rfl

/-- Converse left-associativity formula
$(({!^{\ell} c} \otimes a) \otimes b) \to ({!^{\ell} c} \otimes (a \otimes b))$, encoding the
converse to rule `bangA1` of $\mathsf{acLL}_\Sigma$ (and licensed by `bangA2L` in
$\mathsf{acLL}^+_\Sigma$ when $\mathsf{A2} \in f(\ell)$). -/
def assocLeftConverseFormula (lbl : I) (a b c : IntForm I At) : IntForm I At :=
  .impR (.tensor (.tensor (.bang lbl c) a) b) (.tensor (.bang lbl c) (.tensor a b))

theorem assocLeftConverseFormula_def (lbl : I) (a b c : IntForm I At) :
    assocLeftConverseFormula lbl a b c =
      .impR (.tensor (.tensor (.bang lbl c) a) b) (.tensor (.bang lbl c) (.tensor a b)) := by rfl

end AssocFormulas

section AssocDerivations

variable {I At : Type*} [Preorder I]

/-- When `SubexpAxiom.A2 ∈ sig.f lbl`, the forward right-associativity formula
`assocForwardFormula lbl a b c` is cut-free provable in `AcLLCutFree sig` via `bangA2`. -/
theorem assocForward_provable_acll (sig : SDML I) {lbl : I}
    (hA2 : SubexpAxiom.A2 ∈ sig.f lbl) (a b c : IntForm I At) :
    AcLLCutFree sig none (assocForwardFormula lbl a b c) := by
  have hbc : AcLLCutFree sig (some (.node (.leaf b) (.leaf (.bang lbl c))))
      (.tensor b (.bang lbl c)) := by
    simpa using AcLLCutFree.tensorR (sig := sig) (some (.leaf b)) (some (.leaf (.bang lbl c)))
      b (.bang lbl c) (.init b) (.init (.bang lbl c))
  have habc : AcLLCutFree sig (some (.node (.leaf a) (.node (.leaf b) (.leaf (.bang lbl c)))))
      (.tensor a (.tensor b (.bang lbl c))) := by
    simpa using AcLLCutFree.tensorR (sig := sig) (some (.leaf a))
      (some (.node (.leaf b) (.leaf (.bang lbl c)))) a (.tensor b (.bang lbl c)) (.init a) hbc
  have h1 : AcLLCutFree sig (some (.node (.node (.leaf a) (.leaf b)) (.leaf (.bang lbl c))))
      (.tensor a (.tensor b (.bang lbl c))) := by
    simpa using AcLLCutFree.bangA2 (Θ := .hole)
      ((AllBangAx.leaf_bang_iff lbl c).mpr hA2) (by simpa using habc)
  have h2 : AcLLCutFree sig (some (.node (.leaf (.tensor a b)) (.leaf (.bang lbl c))))
      (.tensor a (.tensor b (.bang lbl c))) := by
    simpa using AcLLCutFree.tensorL (.left .hole (.leaf (.bang lbl c))) a b _ (by simpa using h1)
  have h3 : AcLLCutFree sig (some (.leaf (.tensor (.tensor a b) (.bang lbl c))))
      (.tensor a (.tensor b (.bang lbl c))) := by
    simpa using AcLLCutFree.tensorL .hole (.tensor a b) (.bang lbl c) _ (by simpa using h2)
  exact .impRR none _ _ (by simpa using h3)

/-- Explicit cut-free classical derivation of the translation of `assocForwardFormula lbl a b c`
in `CacLLCutFree sig` when `SubexpAxiom.A2 ∈ sig.f lbl`, using `questA2`. -/
theorem assocForward_translation_provable_cacll (sig : SDML I) {lbl : I}
    (hA2 : SubexpAxiom.A2 ∈ sig.f lbl) (a b c : IntForm I At) :
    CacLLCutFree sig (translatedSequent none (assocForwardFormula lbl a b c)) := by
  let G : ClassForm I At := .tensor a.trans (.tensor b.trans (.bang lbl c.trans))
  let qc : ClassForm I At := .quest lbl c.ntrans
  have hb : CacLLCutFree sig (Struct.mergeRight (some (.leaf b.ntrans)) (.leaf b.trans)) := by
    simpa using CacLLCutFree.init (sig := sig) b.ntrans
  have hc : CacLLCutFree sig (Struct.mergeRight (some (.leaf qc)) (.leaf (.bang lbl c.trans))) := by
    simpa [qc] using CacLLCutFree.init (sig := sig) qc
  have hbc : CacLLCutFree sig (Struct.mergeRight (some (.node (.leaf qc) (.leaf b.ntrans)))
      (.leaf (.tensor b.trans (.bang lbl c.trans)))) := by
    simpa using CacLLCutFree.tensor (some (.leaf qc)) (some (.leaf b.ntrans))
      b.trans (.bang lbl c.trans) hc hb
  have ha : CacLLCutFree sig (Struct.mergeRight (some (.leaf a.ntrans)) (.leaf a.trans)) := by
    simpa using CacLLCutFree.init (sig := sig) a.ntrans
  have habc : CacLLCutFree sig
      (.node (.node (.node (.leaf qc) (.leaf b.ntrans)) (.leaf a.ntrans)) (.leaf G)) := by
    simpa [G] using CacLLCutFree.tensor
      (some (.node (.leaf qc) (.leaf b.ntrans))) (some (.leaf a.ntrans))
      a.trans (.tensor b.trans (.bang lbl c.trans)) hbc ha
  have hpre : CacLLCutFree sig
      (.node (.node (.leaf b.ntrans) (.node (.leaf a.ntrans) (.leaf G))) (.leaf qc)) :=
    .exch (.assoc2 (.assoc2 habc))
  have hq : CacLLCutFree sig
      (.node (.node (.node (.leaf b.ntrans) (.leaf a.ntrans)) (.leaf G)) (.leaf qc)) :=
    .questA2 ((AllQuestAx.leaf_quest_iff lbl c.ntrans).mpr hA2) hpre
  have hpost : CacLLCutFree sig
      (.node (.node (.leaf qc) (.node (.leaf b.ntrans) (.leaf a.ntrans))) (.leaf G)) :=
    .assoc1 (.exch hq)
  have hp1 : CacLLCutFree sig
      (.node (.node (.leaf qc) (.leaf (.parr b.ntrans a.ntrans))) (.leaf G)) := by
    simpa using CacLLCutFree.parr
      (.left (.right (.leaf qc) .hole) (.leaf G)) b.ntrans a.ntrans (by simpa using hpost)
  have hp2 : CacLLCutFree sig
      (.node (.leaf (.parr qc (.parr b.ntrans a.ntrans))) (.leaf G)) := by
    simpa using CacLLCutFree.parr (.left .hole (.leaf G)) qc (.parr b.ntrans a.ntrans)
      (by simpa using hp1)
  simpa [assocForwardFormula, G, qc] using
    CacLLCutFree.parr .hole (.parr qc (.parr b.ntrans a.ntrans)) G (by simpa using hp2)

/-- When `SubexpAxiom.A1 ∈ sig.f lbl`, the $(\mathsf{A2})$-converse formula
`assocConverseFormula lbl a b c` is cut-free provable in `AcLLPlusCutFree sig` via `bangA1R`. -/
theorem assocConverse_provable_acllPlus (sig : SDML I) {lbl : I}
    (hA1 : SubexpAxiom.A1 ∈ sig.f lbl) (a b c : IntForm I At) :
    AcLLPlusCutFree sig none (assocConverseFormula lbl a b c) := by
  have hab : AcLLPlusCutFree sig (some (.node (.leaf a) (.leaf b))) (.tensor a b) := by
    simpa using AcLLPlusCutFree.tensorR (sig := sig) (some (.leaf a)) (some (.leaf b))
      a b (.init a) (.init b)
  have habc : AcLLPlusCutFree sig (some (.node (.node (.leaf a) (.leaf b)) (.leaf (.bang lbl c))))
      (.tensor (.tensor a b) (.bang lbl c)) := by
    simpa using AcLLPlusCutFree.tensorR (sig := sig)
      (some (.node (.leaf a) (.leaf b))) (some (.leaf (.bang lbl c)))
      (.tensor a b) (.bang lbl c) hab (.init (.bang lbl c))
  have h1 : AcLLPlusCutFree sig (some (.node (.leaf a) (.node (.leaf b) (.leaf (.bang lbl c)))))
      (.tensor (.tensor a b) (.bang lbl c)) := by
    simpa using AcLLPlusCutFree.bangA1R (Θ := .hole)
      ((AllBangAx.leaf_bang_iff lbl c).mpr hA1) (by simpa using habc)
  have h2 : AcLLPlusCutFree sig (some (.node (.leaf a) (.leaf (.tensor b (.bang lbl c)))))
      (.tensor (.tensor a b) (.bang lbl c)) := by
    simpa using AcLLPlusCutFree.tensorL (.right (.leaf a) .hole) b (.bang lbl c) _
      (by simpa using h1)
  have h3 : AcLLPlusCutFree sig (some (.leaf (.tensor a (.tensor b (.bang lbl c)))))
      (.tensor (.tensor a b) (.bang lbl c)) := by
    simpa using AcLLPlusCutFree.tensorL .hole a (.tensor b (.bang lbl c)) _ (by simpa using h2)
  exact .impRR none _ _ (by simpa using h3)

/-- Explicit cut-free classical derivation of the translation of `assocConverseFormula lbl a b c`
in `CacLLCutFree sig` when `SubexpAxiom.A1 ∈ sig.f lbl`, using `questA1`. -/
theorem assocConverse_translation_provable_cacll (sig : SDML I) {lbl : I}
    (hA1 : SubexpAxiom.A1 ∈ sig.f lbl) (a b c : IntForm I At) :
    CacLLCutFree sig (translatedSequent none (assocConverseFormula lbl a b c)) := by
  let H : ClassForm I At := .tensor (.tensor a.trans b.trans) (.bang lbl c.trans)
  let qc : ClassForm I At := .quest lbl c.ntrans
  have ha : CacLLCutFree sig (Struct.mergeRight (some (.leaf a.ntrans)) (.leaf a.trans)) := by
    simpa using CacLLCutFree.init (sig := sig) a.ntrans
  have hb : CacLLCutFree sig (Struct.mergeRight (some (.leaf b.ntrans)) (.leaf b.trans)) := by
    simpa using CacLLCutFree.init (sig := sig) b.ntrans
  have hab : CacLLCutFree sig (Struct.mergeRight (some (.node (.leaf b.ntrans) (.leaf a.ntrans)))
      (.leaf (.tensor a.trans b.trans))) := by
    simpa using CacLLCutFree.tensor (some (.leaf b.ntrans)) (some (.leaf a.ntrans))
      a.trans b.trans hb ha
  have hc : CacLLCutFree sig (Struct.mergeRight (some (.leaf qc)) (.leaf (.bang lbl c.trans))) := by
    simpa [qc] using CacLLCutFree.init (sig := sig) qc
  have habc : CacLLCutFree sig
      (.node (.node (.leaf qc) (.node (.leaf b.ntrans) (.leaf a.ntrans))) (.leaf H)) := by
    simpa [H] using CacLLCutFree.tensor (some (.leaf qc))
      (some (.node (.leaf b.ntrans) (.leaf a.ntrans)))
      (.tensor a.trans b.trans) (.bang lbl c.trans) hc hab
  have hpre : CacLLCutFree sig
      (.node (.node (.node (.leaf b.ntrans) (.leaf a.ntrans)) (.leaf H)) (.leaf qc)) :=
    .exch (.assoc2 habc)
  have hq : CacLLCutFree sig
      (.node (.node (.leaf b.ntrans) (.node (.leaf a.ntrans) (.leaf H))) (.leaf qc)) :=
    .questA1 ((AllQuestAx.leaf_quest_iff lbl c.ntrans).mpr hA1) hpre
  have hpost : CacLLCutFree sig
      (.node (.node (.node (.leaf qc) (.leaf b.ntrans)) (.leaf a.ntrans)) (.leaf H)) :=
    .assoc1 (.assoc1 (.exch hq))
  have hp1 : CacLLCutFree sig
      (.node (.node (.leaf (.parr qc b.ntrans)) (.leaf a.ntrans)) (.leaf H)) := by
    simpa using CacLLCutFree.parr (.left (.left .hole (.leaf a.ntrans)) (.leaf H))
      qc b.ntrans (by simpa using hpost)
  have hp2 : CacLLCutFree sig
      (.node (.leaf (.parr (.parr qc b.ntrans) a.ntrans)) (.leaf H)) := by
    simpa using CacLLCutFree.parr (.left .hole (.leaf H)) (.parr qc b.ntrans) a.ntrans
      (by simpa using hp1)
  simpa [assocConverseFormula, H, qc] using
    CacLLCutFree.parr .hole (.parr (.parr qc b.ntrans) a.ntrans) H (by simpa using hp2)

/-- Symmetric forward left-associativity derivability in `AcLLCutFree sig` when
`SubexpAxiom.A1 ∈ sig.f lbl`. -/
theorem assocLeftForward_provable_acll (sig : SDML I) {lbl : I}
    (hA1 : SubexpAxiom.A1 ∈ sig.f lbl) (a b c : IntForm I At) :
    AcLLCutFree sig none (assocLeftForwardFormula lbl a b c) := by
  have hca : AcLLCutFree sig (some (.node (.leaf (.bang lbl c)) (.leaf a)))
      (.tensor (.bang lbl c) a) := by
    simpa using AcLLCutFree.tensorR (sig := sig) (some (.leaf (.bang lbl c))) (some (.leaf a))
      (.bang lbl c) a (.init (.bang lbl c)) (.init a)
  have hcab : AcLLCutFree sig (some (.node (.node (.leaf (.bang lbl c)) (.leaf a)) (.leaf b)))
      (.tensor (.tensor (.bang lbl c) a) b) := by
    simpa using AcLLCutFree.tensorR (sig := sig)
      (some (.node (.leaf (.bang lbl c)) (.leaf a))) (some (.leaf b))
      (.tensor (.bang lbl c) a) b hca (.init b)
  have h1 : AcLLCutFree sig (some (.node (.leaf (.bang lbl c)) (.node (.leaf a) (.leaf b))))
      (.tensor (.tensor (.bang lbl c) a) b) := by
    simpa using AcLLCutFree.bangA1 (Θ := .hole)
      ((AllBangAx.leaf_bang_iff lbl c).mpr hA1) (by simpa using hcab)
  have h2 : AcLLCutFree sig (some (.node (.leaf (.bang lbl c)) (.leaf (.tensor a b))))
      (.tensor (.tensor (.bang lbl c) a) b) := by
    simpa using AcLLCutFree.tensorL (.right (.leaf (.bang lbl c)) .hole) a b _ (by simpa using h1)
  have h3 : AcLLCutFree sig (some (.leaf (.tensor (.bang lbl c) (.tensor a b))))
      (.tensor (.tensor (.bang lbl c) a) b) := by
    simpa using AcLLCutFree.tensorL .hole (.bang lbl c) (.tensor a b) _ (by simpa using h2)
  exact .impRR none _ _ (by simpa using h3)

/-- When `SubexpAxiom.A2 ∈ sig.f lbl`, the $(\mathsf{A1})$-converse formula
`assocLeftConverseFormula lbl a b c` is cut-free provable in `AcLLPlusCutFree sig` via `bangA2L`. -/
theorem assocLeftConverse_provable_acllPlus (sig : SDML I) {lbl : I}
    (hA2 : SubexpAxiom.A2 ∈ sig.f lbl) (a b c : IntForm I At) :
    AcLLPlusCutFree sig none (assocLeftConverseFormula lbl a b c) := by
  have hab : AcLLPlusCutFree sig (some (.node (.leaf a) (.leaf b))) (.tensor a b) := by
    simpa using AcLLPlusCutFree.tensorR (sig := sig) (some (.leaf a)) (some (.leaf b))
      a b (.init a) (.init b)
  have hcab : AcLLPlusCutFree sig (some (.node (.leaf (.bang lbl c)) (.node (.leaf a) (.leaf b))))
      (.tensor (.bang lbl c) (.tensor a b)) := by
    simpa using AcLLPlusCutFree.tensorR (sig := sig) (some (.leaf (.bang lbl c)))
      (some (.node (.leaf a) (.leaf b))) (.bang lbl c) (.tensor a b) (.init (.bang lbl c)) hab
  have h1 : AcLLPlusCutFree sig (some (.node (.node (.leaf (.bang lbl c)) (.leaf a)) (.leaf b)))
      (.tensor (.bang lbl c) (.tensor a b)) := by
    simpa using AcLLPlusCutFree.bangA2L (Θ := .hole)
      ((AllBangAx.leaf_bang_iff lbl c).mpr hA2) (by simpa using hcab)
  have h2 : AcLLPlusCutFree sig (some (.node (.leaf (.tensor (.bang lbl c) a)) (.leaf b)))
      (.tensor (.bang lbl c) (.tensor a b)) := by
    simpa using AcLLPlusCutFree.tensorL (.left .hole (.leaf b)) (.bang lbl c) a _
      (by simpa using h1)
  have h3 : AcLLPlusCutFree sig (some (.leaf (.tensor (.tensor (.bang lbl c) a) b)))
      (.tensor (.bang lbl c) (.tensor a b)) := by
    simpa using AcLLPlusCutFree.tensorL .hole (.tensor (.bang lbl c) a) b _ (by simpa using h2)
  exact .impRR none _ _ (by simpa using h3)

/-- Cut-free classical derivability of the translation of `assocLeftConverseFormula lbl a b c` in
`CacLLCutFree sig` when `SubexpAxiom.A2 ∈ sig.f lbl`. -/
theorem assocLeftConverse_translation_provable_cacll (sig : SDML I) {lbl : I}
    (hA2 : SubexpAxiom.A2 ∈ sig.f lbl) (a b c : IntForm I At) :
    CacLLCutFree sig (translatedSequent none (assocLeftConverseFormula lbl a b c)) :=
  acllPlusCutFree_soundness (assocLeftConverse_provable_acllPlus sig hA2 a b c)

end AssocDerivations

/-! ### Finite Residuated Non-Associative Magma Quantale Countermodels -/

section MagmaQuantale

private abbrev MagmaQ := Fin 8 → Bool

private def any8 (p : Fin 8 → Bool) : Bool :=
  p 0 || p 1 || p 2 || p 3 || p 4 || p 5 || p 6 || p 7

private def all8 (p : Fin 8 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7

private theorem any8_eq_true_iff (p : Fin 8 → Bool) :
    any8 p = true ↔ ∃ i : Fin 8, p i = true := by
  unfold any8
  constructor
  · intro h
    simp only [Bool.or_eq_true] at h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩
    · exact ⟨7, h⟩
  · rintro ⟨⟨i, hi⟩, hp⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inl
        (Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inl
          (Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inl
            (Bool.or_eq_true _ _ |>.mpr (Or.inl hp)))))))))))))
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inl
        (Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inl
          (Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inl
            (Bool.or_eq_true _ _ |>.mpr (Or.inr hp)))))))))))))
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inl
        (Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inl
          (Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inr hp)))))))))))
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inl
        (Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inl
          (Bool.or_eq_true _ _ |>.mpr (Or.inr hp)))))))))
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inl
        (Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inr hp)))))))
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inl
        (Bool.or_eq_true _ _ |>.mpr (Or.inr hp)))))
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr (Or.inr hp)))
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inr hp)

private theorem all8_eq_true_iff (p : Fin 8 → Bool) :
    all8 p = true ↔ ∀ i : Fin 8, p i = true := by
  unfold all8
  constructor
  · intro h ⟨i, hi⟩
    simp only [Bool.and_eq_true] at h
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.1.1.1.1.1.1.1
    · exact h.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.2
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · intro h
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩, h 7⟩

private def leQ (X Y : MagmaQ) : Prop :=
  ∀ k : Fin 8, X k = true → Y k = true

private def subQ (X Y : MagmaQ) : Bool :=
  all8 (fun k => !X k || Y k)

private theorem subQ_eq_true_iff (X Y : MagmaQ) : subQ X Y = true ↔ leQ X Y := by
  rw [subQ, all8_eq_true_iff]
  refine forall_congr' (fun k => ?_)
  cases X k <;> cases Y k <;> decide

private def singleQ (i : Fin 8) : MagmaQ := fun k => k == i
private def pairQ (i j : Fin 8) : MagmaQ := fun k => k == i || k == j
private def oneQ : MagmaQ := singleQ 0
private def ampQ (X Y : MagmaQ) : MagmaQ := fun k => X k && Y k
private def oplusQ (X Y : MagmaQ) : MagmaQ := fun k => X k || Y k
private def bangQ (X : MagmaQ) : MagmaQ := fun k => (k == 0 || k == 3) && X k

private def mulQ (mb : Fin 8 → Fin 8 → MagmaQ) (X Y : MagmaQ) : MagmaQ :=
  fun k => any8 (fun i => X i && any8 (fun j => Y j && mb i j k))

private def impRQ (mb : Fin 8 → Fin 8 → MagmaQ) (X Z : MagmaQ) : MagmaQ :=
  fun y => all8 (fun x => !X x || subQ (mb x y) Z)

private def impLQ (mb : Fin 8 → Fin 8 → MagmaQ) (Z Y : MagmaQ) : MagmaQ :=
  fun x => all8 (fun y => !Y y || subQ (mb x y) Z)

private theorem leQ_refl (X : MagmaQ) : leQ X X := fun _ h => h

private theorem leQ_trans {X Y Z : MagmaQ} (h₁ : leQ X Y) (h₂ : leQ Y Z) : leQ X Z :=
  fun k hk => h₂ k (h₁ k hk)

private theorem mulQ_eq_true_iff (mb : Fin 8 → Fin 8 → MagmaQ) (X Y : MagmaQ) (k : Fin 8) :
    mulQ mb X Y k = true ↔ ∃ i j : Fin 8, X i = true ∧ Y j = true ∧ mb i j k = true := by
  unfold mulQ
  rw [any8_eq_true_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [Bool.and_eq_true, any8_eq_true_iff] at hi
    obtain ⟨hXi, j, hj⟩ := hi
    rw [Bool.and_eq_true] at hj
    exact ⟨i, j, hXi, hj.1, hj.2⟩
  · rintro ⟨i, j, hXi, hYj, hmb⟩
    refine ⟨i, ?_⟩
    rw [Bool.and_eq_true, any8_eq_true_iff]
    exact ⟨hXi, j, Bool.and_eq_true _ _ |>.mpr ⟨hYj, hmb⟩⟩

private theorem mulQ_mono {mb : Fin 8 → Fin 8 → MagmaQ} {X₁ X₂ Y₁ Y₂ : MagmaQ}
    (hX : leQ X₁ X₂) (hY : leQ Y₁ Y₂) : leQ (mulQ mb X₁ Y₁) (mulQ mb X₂ Y₂) := by
  intro k hk
  obtain ⟨i, j, hi, hj, hmb⟩ := (mulQ_eq_true_iff mb X₁ Y₁ k).mp hk
  exact (mulQ_eq_true_iff mb X₂ Y₂ k).mpr ⟨i, j, hX i hi, hY j hj, hmb⟩

private theorem mulQ_single_single (mb : Fin 8 → Fin 8 → MagmaQ) (x y : Fin 8) :
    mulQ mb (singleQ x) (singleQ y) = mb x y := by
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [mulQ_eq_true_iff]
  constructor
  · rintro ⟨i, j, hi, hj, hmb⟩
    simp only [singleQ, beq_iff_eq] at hi hj
    subst hi hj
    exact hmb
  · intro hmb
    exact ⟨x, y, by simp [singleQ], by simp [singleQ], hmb⟩

private theorem mulQ_le_iff_impRQ (mb : Fin 8 → Fin 8 → MagmaQ) (X Y Z : MagmaQ) :
    leQ (mulQ mb X Y) Z ↔ leQ Y (impRQ mb X Z) := by
  constructor
  · intro h y hy
    rw [impRQ, all8_eq_true_iff]
    intro x
    cases hXx : X x with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or, subQ_eq_true_iff]
      intro k hmb
      exact h k ((mulQ_eq_true_iff mb X Y k).mpr ⟨x, y, hXx, hy, hmb⟩)
  · intro h k hk
    obtain ⟨x, y, hXx, hYy, hmb⟩ := (mulQ_eq_true_iff mb X Y k).mp hk
    have hy := h y hYy
    rw [impRQ, all8_eq_true_iff] at hy
    have hxy := hy x
    simp only [hXx, Bool.not_true, Bool.false_or, subQ_eq_true_iff] at hxy
    exact hxy k hmb

private theorem mulQ_le_iff_impLQ (mb : Fin 8 → Fin 8 → MagmaQ) (X Y Z : MagmaQ) :
    leQ (mulQ mb X Y) Z ↔ leQ X (impLQ mb Z Y) := by
  constructor
  · intro h x hx
    rw [impLQ, all8_eq_true_iff]
    intro y
    cases hYy : Y y with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or, subQ_eq_true_iff]
      intro k hmb
      exact h k ((mulQ_eq_true_iff mb X Y k).mpr ⟨x, y, hx, hYy, hmb⟩)
  · intro h k hk
    obtain ⟨x, y, hXx, hYy, hmb⟩ := (mulQ_eq_true_iff mb X Y k).mp hk
    have hx := h x hXx
    rw [impLQ, all8_eq_true_iff] at hx
    have hxy := hx y
    simp only [hYy, Bool.not_true, Bool.false_or, subQ_eq_true_iff] at hxy
    exact hxy k hmb

private theorem mulQ_oplus_left (mb : Fin 8 → Fin 8 → MagmaQ) (X₁ X₂ Y : MagmaQ) :
    mulQ mb (oplusQ X₁ X₂) Y = oplusQ (mulQ mb X₁ Y) (mulQ mb X₂ Y) := by
  funext k
  apply Bool.eq_iff_iff.mpr
  simp only [oplusQ, Bool.or_eq_true, mulQ_eq_true_iff]
  constructor
  · rintro ⟨i, j, hi | hi, hj, hmb⟩
    · exact Or.inl ⟨i, j, hi, hj, hmb⟩
    · exact Or.inr ⟨i, j, hi, hj, hmb⟩
  · rintro (⟨i, j, hi, hj, hmb⟩ | ⟨i, j, hi, hj, hmb⟩)
    · exact ⟨i, j, Or.inl hi, hj, hmb⟩
    · exact ⟨i, j, Or.inr hi, hj, hmb⟩

private theorem mulQ_oplus_right (mb : Fin 8 → Fin 8 → MagmaQ) (X Y₁ Y₂ : MagmaQ) :
    mulQ mb X (oplusQ Y₁ Y₂) = oplusQ (mulQ mb X Y₁) (mulQ mb X Y₂) := by
  funext k
  apply Bool.eq_iff_iff.mpr
  simp only [oplusQ, Bool.or_eq_true, mulQ_eq_true_iff]
  constructor
  · rintro ⟨i, j, hi, hj | hj, hmb⟩
    · exact Or.inl ⟨i, j, hi, hj, hmb⟩
    · exact Or.inr ⟨i, j, hi, hj, hmb⟩
  · rintro (⟨i, j, hi, hj, hmb⟩ | ⟨i, j, hi, hj, hmb⟩)
    · exact ⟨i, j, hi, Or.inl hj, hmb⟩
    · exact ⟨i, j, hi, Or.inr hj, hmb⟩

private def isUnitalBang (mb : Fin 8 → Fin 8 → MagmaQ) : Bool :=
  all8 (fun x => all8 (fun k => mb 0 x k == singleQ x k && mb x 0 k == singleQ x k)) &&
    subQ (mb 0 0) (pairQ 0 3) && subQ (mb 0 3) (pairQ 0 3) &&
    subQ (mb 3 0) (pairQ 0 3) && subQ (mb 3 3) (pairQ 0 3)

private theorem mulQ_one_left {mb : Fin 8 → Fin 8 → MagmaQ} (h : isUnitalBang mb = true)
    (X : MagmaQ) : mulQ mb oneQ X = X := by
  simp only [isUnitalBang, Bool.and_eq_true, all8_eq_true_iff, beq_iff_eq] at h
  have hu := h.1.1.1.1
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [mulQ_eq_true_iff]
  constructor
  · rintro ⟨i, j, hi, hj, hmb⟩
    simp only [oneQ, singleQ, beq_iff_eq] at hi
    subst hi
    rw [(hu j k).1] at hmb
    simp only [singleQ, beq_iff_eq] at hmb
    exact hmb ▸ hj
  · intro hk
    refine ⟨0, k, by simp [oneQ, singleQ], hk, ?_⟩
    rw [(hu k k).1]
    simp [singleQ]

private theorem mulQ_one_right {mb : Fin 8 → Fin 8 → MagmaQ} (h : isUnitalBang mb = true)
    (X : MagmaQ) : mulQ mb X oneQ = X := by
  simp only [isUnitalBang, Bool.and_eq_true, all8_eq_true_iff, beq_iff_eq] at h
  have hu := h.1.1.1.1
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [mulQ_eq_true_iff]
  constructor
  · rintro ⟨i, j, hi, hj, hmb⟩
    simp only [oneQ, singleQ, beq_iff_eq] at hj
    subst hj
    rw [(hu i k).2] at hmb
    simp only [singleQ, beq_iff_eq] at hmb
    exact hmb ▸ hi
  · intro hk
    refine ⟨k, 0, hk, by simp [oneQ, singleQ], ?_⟩
    rw [(hu k k).2]
    simp [singleQ]

private theorem mulQ_pair03_closed {mb : Fin 8 → Fin 8 → MagmaQ} (h : isUnitalBang mb = true)
    {U V : MagmaQ} (hU : leQ U (pairQ 0 3)) (hV : leQ V (pairQ 0 3)) :
    leQ (mulQ mb U V) (pairQ 0 3) := by
  simp only [isUnitalBang, Bool.and_eq_true, subQ_eq_true_iff] at h
  intro k hk
  obtain ⟨i, j, hi, hj, hmb⟩ := (mulQ_eq_true_iff mb U V k).mp hk
  have hi' := hU i hi
  have hj' := hV j hj
  simp only [pairQ, Bool.or_eq_true, beq_iff_eq] at hi' hj'
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact h.1.1.1.2 k hmb
  · exact h.1.1.2 k hmb
  · exact h.1.2 k hmb
  · exact h.2 k hmb

private def holdsA1L (mb : Fin 8 → Fin 8 → MagmaQ) : Bool :=
  all8 (fun u => !(u == 0 || u == 3) ||
    all8 (fun x => all8 (fun y =>
      subQ (mulQ mb (singleQ u) (mb x y)) (mulQ mb (mb u x) (singleQ y)))))

private def holdsA1M (mb : Fin 8 → Fin 8 → MagmaQ) : Bool :=
  all8 (fun u => !(u == 0 || u == 3) ||
    all8 (fun x => all8 (fun y =>
      subQ (mulQ mb (mb x u) (singleQ y)) (mulQ mb (singleQ x) (mb u y)))))

private def holdsA1R (mb : Fin 8 → Fin 8 → MagmaQ) : Bool :=
  all8 (fun u => !(u == 0 || u == 3) ||
    all8 (fun x => all8 (fun y =>
      subQ (mulQ mb (singleQ x) (mb y u)) (mulQ mb (mb x y) (singleQ u)))))

private def holdsA2L (mb : Fin 8 → Fin 8 → MagmaQ) : Bool :=
  all8 (fun u => !(u == 0 || u == 3) ||
    all8 (fun x => all8 (fun y =>
      subQ (mulQ mb (mb u x) (singleQ y)) (mulQ mb (singleQ u) (mb x y)))))

private def holdsA2M (mb : Fin 8 → Fin 8 → MagmaQ) : Bool :=
  all8 (fun u => !(u == 0 || u == 3) ||
    all8 (fun x => all8 (fun y =>
      subQ (mulQ mb (singleQ x) (mb u y)) (mulQ mb (mb x u) (singleQ y)))))

private def holdsA2R (mb : Fin 8 → Fin 8 → MagmaQ) : Bool :=
  all8 (fun u => !(u == 0 || u == 3) ||
    all8 (fun x => all8 (fun y =>
      subQ (mulQ mb (mb x y) (singleQ u)) (mulQ mb (singleQ x) (mb y u)))))

private theorem mulQ_triple_of_basis
    (F G : MagmaQ → MagmaQ → MagmaQ → MagmaQ)
    (hF : ∀ (X Y Z : MagmaQ) (k : Fin 8), F X Y Z k = true →
      ∃ x y z : Fin 8, X x = true ∧ Y y = true ∧ Z z = true ∧
        F (singleQ x) (singleQ y) (singleQ z) k = true)
    (hG : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : MagmaQ}, leQ X₁ X₂ → leQ Y₁ Y₂ → leQ Z₁ Z₂ →
      leQ (G X₁ Y₁ Z₁) (G X₂ Y₂ Z₂))
    (hbase : ∀ x y z : Fin 8, pairQ 0 3 x = true →
      leQ (F (singleQ x) (singleQ y) (singleQ z)) (G (singleQ x) (singleQ y) (singleQ z)))
    {U : MagmaQ} (X Y : MagmaQ) (hU : leQ U (pairQ 0 3)) :
    leQ (F U X Y) (G U X Y) := by
  intro k hk
  obtain ⟨x, y, z, hx, hy, hz, hf⟩ := hF U X Y k hk
  have h1 := hbase x y z (hU x hx) k hf
  refine hG (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) k h1
  · simp only [singleQ, beq_iff_eq] at hi; exact hi ▸ hx
  · simp only [singleQ, beq_iff_eq] at hi; exact hi ▸ hy
  · simp only [singleQ, beq_iff_eq] at hi; exact hi ▸ hz

private theorem decomp_right_assoc (mb : Fin 8 → Fin 8 → MagmaQ) (X Y Z : MagmaQ) (k : Fin 8)
    (hk : mulQ mb X (mulQ mb Y Z) k = true) :
    ∃ x y z : Fin 8, X x = true ∧ Y y = true ∧ Z z = true ∧
      mulQ mb (singleQ x) (mulQ mb (singleQ y) (singleQ z)) k = true := by
  obtain ⟨x, w, hx, hw, hxw⟩ := (mulQ_eq_true_iff mb X (mulQ mb Y Z) k).mp hk
  obtain ⟨y, z, hy, hz, hyz⟩ := (mulQ_eq_true_iff mb Y Z w).mp hw
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  rw [mulQ_single_single]
  exact (mulQ_eq_true_iff mb (singleQ x) (mb y z) k).mpr ⟨x, w, by simp [singleQ], hyz, hxw⟩

private theorem decomp_left_assoc (mb : Fin 8 → Fin 8 → MagmaQ) (X Y Z : MagmaQ) (k : Fin 8)
    (hk : mulQ mb (mulQ mb X Y) Z k = true) :
    ∃ x y z : Fin 8, X x = true ∧ Y y = true ∧ Z z = true ∧
      mulQ mb (mulQ mb (singleQ x) (singleQ y)) (singleQ z) k = true := by
  obtain ⟨w, z, hw, hz, hwz⟩ := (mulQ_eq_true_iff mb (mulQ mb X Y) Z k).mp hk
  obtain ⟨x, y, hx, hy, hxy⟩ := (mulQ_eq_true_iff mb X Y w).mp hw
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  rw [mulQ_single_single]
  exact (mulQ_eq_true_iff mb (mb x y) (singleQ z) k).mpr ⟨w, z, hxy, by simp [singleQ], hwz⟩

private theorem leQ_of_holdsA1L {mb : Fin 8 → Fin 8 → MagmaQ} (h : holdsA1L mb = true)
    {U : MagmaQ} (X Y : MagmaQ) (hU : leQ U (pairQ 0 3)) :
    leQ (mulQ mb U (mulQ mb X Y)) (mulQ mb (mulQ mb U X) Y) := by
  refine mulQ_triple_of_basis (fun A B C => mulQ mb A (mulQ mb B C))
    (fun A B C => mulQ mb (mulQ mb A B) C) (decomp_right_assoc mb)
    (fun hA hB hC => mulQ_mono (mulQ_mono hA hB) hC) (fun u x y hu => ?_) X Y hU
  rw [holdsA1L, all8_eq_true_iff] at h
  have hu' := h u; simp only [pairQ] at hu
  simp only [hu, Bool.not_true, Bool.false_or, all8_eq_true_iff, subQ_eq_true_iff] at hu'
  simpa only [mulQ_single_single] using hu' x y

private theorem leQ_of_holdsA1M {mb : Fin 8 → Fin 8 → MagmaQ} (h : holdsA1M mb = true)
    {U : MagmaQ} (X Y : MagmaQ) (hU : leQ U (pairQ 0 3)) :
    leQ (mulQ mb (mulQ mb X U) Y) (mulQ mb X (mulQ mb U Y)) := by
  refine mulQ_triple_of_basis (fun A B C => mulQ mb (mulQ mb B A) C)
    (fun A B C => mulQ mb B (mulQ mb A C))
    (fun A B C k hk => by
      obtain ⟨x, u, y, hx, hu, hy, h1⟩ := decomp_left_assoc mb B A C k hk
      exact ⟨u, x, y, hu, hx, hy, h1⟩)
    (fun hA hB hC => mulQ_mono hB (mulQ_mono hA hC)) (fun u x y hu => ?_) X Y hU
  rw [holdsA1M, all8_eq_true_iff] at h
  have hu' := h u; simp only [pairQ] at hu
  simp only [hu, Bool.not_true, Bool.false_or, all8_eq_true_iff, subQ_eq_true_iff] at hu'
  simpa only [mulQ_single_single] using hu' x y

private theorem leQ_of_holdsA1R {mb : Fin 8 → Fin 8 → MagmaQ} (h : holdsA1R mb = true)
    {U : MagmaQ} (X Y : MagmaQ) (hU : leQ U (pairQ 0 3)) :
    leQ (mulQ mb X (mulQ mb Y U)) (mulQ mb (mulQ mb X Y) U) := by
  refine mulQ_triple_of_basis (fun A B C => mulQ mb B (mulQ mb C A))
    (fun A B C => mulQ mb (mulQ mb B C) A)
    (fun A B C k hk => by
      obtain ⟨x, y, u, hx, hy, hu, h1⟩ := decomp_right_assoc mb B C A k hk
      exact ⟨u, x, y, hu, hx, hy, h1⟩)
    (fun hA hB hC => mulQ_mono (mulQ_mono hB hC) hA) (fun u x y hu => ?_) X Y hU
  rw [holdsA1R, all8_eq_true_iff] at h
  have hu' := h u; simp only [pairQ] at hu
  simp only [hu, Bool.not_true, Bool.false_or, all8_eq_true_iff, subQ_eq_true_iff] at hu'
  simpa only [mulQ_single_single] using hu' x y

private theorem leQ_of_holdsA2L {mb : Fin 8 → Fin 8 → MagmaQ} (h : holdsA2L mb = true)
    {U : MagmaQ} (X Y : MagmaQ) (hU : leQ U (pairQ 0 3)) :
    leQ (mulQ mb (mulQ mb U X) Y) (mulQ mb U (mulQ mb X Y)) := by
  refine mulQ_triple_of_basis (fun A B C => mulQ mb (mulQ mb A B) C)
    (fun A B C => mulQ mb A (mulQ mb B C)) (decomp_left_assoc mb)
    (fun hA hB hC => mulQ_mono hA (mulQ_mono hB hC)) (fun u x y hu => ?_) X Y hU
  rw [holdsA2L, all8_eq_true_iff] at h
  have hu' := h u; simp only [pairQ] at hu
  simp only [hu, Bool.not_true, Bool.false_or, all8_eq_true_iff, subQ_eq_true_iff] at hu'
  simpa only [mulQ_single_single] using hu' x y

private theorem leQ_of_holdsA2M {mb : Fin 8 → Fin 8 → MagmaQ} (h : holdsA2M mb = true)
    {U : MagmaQ} (X Y : MagmaQ) (hU : leQ U (pairQ 0 3)) :
    leQ (mulQ mb X (mulQ mb U Y)) (mulQ mb (mulQ mb X U) Y) := by
  refine mulQ_triple_of_basis (fun A B C => mulQ mb B (mulQ mb A C))
    (fun A B C => mulQ mb (mulQ mb B A) C)
    (fun A B C k hk => by
      obtain ⟨x, u, y, hx, hu, hy, h1⟩ := decomp_right_assoc mb B A C k hk
      exact ⟨u, x, y, hu, hx, hy, h1⟩)
    (fun hA hB hC => mulQ_mono (mulQ_mono hB hA) hC) (fun u x y hu => ?_) X Y hU
  rw [holdsA2M, all8_eq_true_iff] at h
  have hu' := h u; simp only [pairQ] at hu
  simp only [hu, Bool.not_true, Bool.false_or, all8_eq_true_iff, subQ_eq_true_iff] at hu'
  simpa only [mulQ_single_single] using hu' x y

private theorem leQ_of_holdsA2R {mb : Fin 8 → Fin 8 → MagmaQ} (h : holdsA2R mb = true)
    {U : MagmaQ} (X Y : MagmaQ) (hU : leQ U (pairQ 0 3)) :
    leQ (mulQ mb (mulQ mb X Y) U) (mulQ mb X (mulQ mb Y U)) := by
  refine mulQ_triple_of_basis (fun A B C => mulQ mb (mulQ mb B C) A)
    (fun A B C => mulQ mb B (mulQ mb C A))
    (fun A B C k hk => by
      obtain ⟨x, y, u, hx, hy, hu, h1⟩ := decomp_left_assoc mb B C A k hk
      exact ⟨u, x, y, hu, hx, hy, h1⟩)
    (fun hA hB hC => mulQ_mono hB (mulQ_mono hC hA)) (fun u x y hu => ?_) X Y hU
  rw [holdsA2R, all8_eq_true_iff] at h
  have hu' := h u; simp only [pairQ] at hu
  simp only [hu, Bool.not_true, Bool.false_or, all8_eq_true_iff, subQ_eq_true_iff] at hu'
  simpa only [mulQ_single_single] using hu' x y

private def evalForm {I At : Type*} (mb : Fin 8 → Fin 8 → MagmaQ) (v : At → MagmaQ) :
    IntForm I At → MagmaQ
  | .atom p => v p
  | .tensor A B => mulQ mb (evalForm mb v A) (evalForm mb v B)
  | .impR A B => impRQ mb (evalForm mb v A) (evalForm mb v B)
  | .impL B A => impLQ mb (evalForm mb v B) (evalForm mb v A)
  | .amp A B => ampQ (evalForm mb v A) (evalForm mb v B)
  | .oplus A B => oplusQ (evalForm mb v A) (evalForm mb v B)
  | .bang _ A => bangQ (evalForm mb v A)
  | .one => oneQ
  | .top => fun _ => true

private def evalTree {I At : Type*} (mb : Fin 8 → Fin 8 → MagmaQ) (v : At → MagmaQ) :
    BinTree (IntForm I At) → MagmaQ
  | .leaf A => evalForm mb v A
  | .node l r => mulQ mb (evalTree mb v l) (evalTree mb v r)

private def evalStruct {I At : Type*} (mb : Fin 8 → Fin 8 → MagmaQ) (v : At → MagmaQ) :
    Struct (IntForm I At) → MagmaQ
  | none => oneQ
  | some t => evalTree mb v t

private theorem evalStruct_merge {I At : Type*} {mb : Fin 8 → Fin 8 → MagmaQ}
    (hu : isUnitalBang mb = true) (v : At → MagmaQ) (s₁ s₂ : Struct (IntForm I At)) :
    evalStruct mb v (Struct.merge s₁ s₂) =
      mulQ mb (evalStruct mb v s₁) (evalStruct mb v s₂) := by
  cases s₁ with
  | none => rw [Struct.merge_none_left]; exact (mulQ_one_left hu _).symm
  | some t₁ =>
    cases s₂ with
    | none => rw [Struct.merge_none_right]; exact (mulQ_one_right hu _).symm
    | some t₂ => rw [Struct.merge_some_some]; rfl

private theorem evalTree_mergeRight {I At : Type*} {mb : Fin 8 → Fin 8 → MagmaQ}
    (hu : isUnitalBang mb = true) (v : At → MagmaQ) (s : Struct (IntForm I At))
    (t : BinTree (IntForm I At)) :
    evalTree mb v (Struct.mergeRight s t) = mulQ mb (evalStruct mb v s) (evalTree mb v t) := by
  cases s with
  | none => rw [Struct.mergeRight_none]; exact (mulQ_one_left hu _).symm
  | some l => rw [Struct.mergeRight_some]; rfl

private theorem evalTree_mergeLeft {I At : Type*} {mb : Fin 8 → Fin 8 → MagmaQ}
    (hu : isUnitalBang mb = true) (v : At → MagmaQ) (t : BinTree (IntForm I At))
    (s : Struct (IntForm I At)) :
    evalTree mb v (Struct.mergeLeft t s) = mulQ mb (evalTree mb v t) (evalStruct mb v s) := by
  cases s with
  | none => rw [Struct.mergeLeft_none]; exact (mulQ_one_right hu _).symm
  | some r => rw [Struct.mergeLeft_some]; rfl

private theorem evalStruct_fillStruct_mono {I At : Type*} {mb : Fin 8 → Fin 8 → MagmaQ}
    (hu : isUnitalBang mb = true) (v : At → MagmaQ) (Θ : Ctx (IntForm I At))
    {s₁ s₂ : Struct (IntForm I At)} (hs : leQ (evalStruct mb v s₁) (evalStruct mb v s₂)) :
    leQ (evalStruct mb v (Θ.fillStruct s₁)) (evalStruct mb v (Θ.fillStruct s₂)) := by
  induction Θ with
  | hole => simpa only [Ctx.fillStruct_hole] using hs
  | left c r ih =>
    simp only [Ctx.fillStruct_left, evalStruct_merge hu]
    exact mulQ_mono ih (leQ_refl _)
  | right l c ih =>
    simp only [Ctx.fillStruct_right, evalStruct_merge hu]
    exact mulQ_mono (leQ_refl _) ih

private theorem evalTree_fill_mono {I At : Type*} {mb : Fin 8 → Fin 8 → MagmaQ}
    (hu : isUnitalBang mb = true) (v : At → MagmaQ) (Θ : Ctx (IntForm I At))
    {t₁ t₂ : BinTree (IntForm I At)} (ht : leQ (evalTree mb v t₁) (evalTree mb v t₂)) :
    leQ (evalTree mb v (Θ.fill t₁)) (evalTree mb v (Θ.fill t₂)) := by
  have h := evalStruct_fillStruct_mono hu v Θ (s₁ := some t₁) (s₂ := some t₂) ht
  simpa only [Ctx.fillStruct_some, evalStruct] using h

private theorem step_ctx {I At : Type*} {mb : Fin 8 → Fin 8 → MagmaQ}
    (hu : isUnitalBang mb = true) (v : At → MagmaQ) (Θ : Ctx (IntForm I At))
    {t₁ t₂ : BinTree (IntForm I At)} {C : IntForm I At}
    (ih : leQ (evalStruct mb v (some (Θ.fill t₂))) (evalForm mb v C))
    (ht : leQ (evalTree mb v t₁) (evalTree mb v t₂)) :
    leQ (evalStruct mb v (some (Θ.fill t₁))) (evalForm mb v C) :=
  leQ_trans (evalTree_fill_mono hu v Θ ht) ih

private theorem evalTree_fill_oplus {I At : Type*} (mb : Fin 8 → Fin 8 → MagmaQ)
    (v : At → MagmaQ) (Θ : Ctx (IntForm I At)) (A B : IntForm I At) :
    evalTree mb v (Θ.fill (.leaf (.oplus A B))) =
      oplusQ (evalTree mb v (Θ.fill (.leaf A))) (evalTree mb v (Θ.fill (.leaf B))) := by
  induction Θ with
  | hole => rw [Ctx.fill_hole, Ctx.fill_hole, Ctx.fill_hole]; rfl
  | left c r ih => simp only [Ctx.fill_left, evalTree, ih, mulQ_oplus_left]
  | right l c ih => simp only [Ctx.fill_right, evalTree, ih, mulQ_oplus_right]

private theorem exists_mem_of_allBangAx {I At : Type*} [Preorder I] {sig : SDML I}
    {ax : SubexpAxiom} {Δ : BinTree (IntForm I At)} (hΔ : AllBangAx sig ax Δ) :
    ∃ k, ax ∈ sig.f k := by
  induction Δ with
  | leaf G =>
    obtain ⟨k, _, _, hk⟩ := (AllBangAx.leaf_iff G).mp hΔ
    exact ⟨k, hk⟩
  | node l r ihl _ => exact ihl ((AllBangAx.node_iff l r).mp hΔ).1

private theorem evalTree_le_pair03_of_allBangAx {I At : Type*} [Preorder I] {sig : SDML I}
    {ax : SubexpAxiom} {mb : Fin 8 → Fin 8 → MagmaQ} (hu : isUnitalBang mb = true)
    (v : At → MagmaQ) {Δ : BinTree (IntForm I At)} (hΔ : AllBangAx sig ax Δ) :
    leQ (evalTree mb v Δ) (pairQ 0 3) := by
  induction Δ with
  | leaf G =>
    obtain ⟨k, A, rfl, _⟩ := (AllBangAx.leaf_iff G).mp hΔ
    exact fun x hx => (Bool.and_eq_true _ _ |>.mp hx).1
  | node l r ihl ihr =>
    obtain ⟨hl, hr⟩ := (AllBangAx.node_iff l r).mp hΔ
    exact mulQ_pair03_closed hu (ihl hl) (ihr hr)

private theorem upsetInt_eq_and_le_pair03 {I At : Type*} [Preorder I] {sig : SDML I}
    (hnoW : ∀ k, SubexpAxiom.W ∉ sig.f k) {mb : Fin 8 → Fin 8 → MagmaQ}
    (hu : isUnitalBang mb = true) (v : At → MagmaQ) {i : I}
    {Γ : BinTree (IntForm I At)} {s : Struct (IntForm I At)}
    (hup : upsetInt sig i Γ = some s) :
    s = some Γ ∧ leQ (evalTree mb v Γ) (pairQ 0 3) := by
  induction Γ generalizing s with
  | leaf G =>
    obtain ⟨k, A, rfl, ⟨_, rfl⟩ | ⟨_, hW, _⟩⟩ := (upsetInt_leaf_eq_some_iff G s).mp hup
    · exact ⟨rfl, fun x hx => (Bool.and_eq_true _ _ |>.mp hx).1⟩
    · exact False.elim (hnoW k hW)
  | node l r ihl ihr =>
    cases hl : upsetInt sig i l with
    | none => simp [hl] at hup
    | some s₁ =>
      cases hr : upsetInt sig i r with
      | none => simp [hl, hr] at hup
      | some s₂ =>
        obtain ⟨rfl, hle₁⟩ := ihl hl
        obtain ⟨rfl, hle₂⟩ := ihr hr
        have hs : some (BinTree.node l r) = s := by simpa [hl, hr] using hup
        exact ⟨hs.symm, mulQ_pair03_closed hu hle₁ hle₂⟩

private theorem prom_magma_sound {I At : Type*} [Preorder I] {sig : SDML I}
    (hnoW : ∀ k, SubexpAxiom.W ∉ sig.f k) {mb : Fin 8 → Fin 8 → MagmaQ}
    (hu : isUnitalBang mb = true) (v : At → MagmaQ) {i : I}
    {Γ Γ' : Struct (IntForm I At)} {A : IntForm I At}
    (hup : upsetIntStruct sig i Γ = some Γ')
    (ih : leQ (evalStruct mb v Γ') (evalForm mb v A)) :
    leQ (evalStruct mb v Γ) (bangQ (evalForm mb v A)) := by
  cases Γ with
  | none =>
    simp only [upsetIntStruct_none, Option.some.injEq] at hup
    subst hup
    intro x hx
    simp only [evalStruct, oneQ, singleQ, beq_iff_eq] at hx
    subst hx
    exact Bool.and_eq_true _ _ |>.mpr ⟨by decide, ih 0 (by simp [evalStruct, oneQ, singleQ])⟩
  | some t =>
    rw [upsetIntStruct_some] at hup
    obtain ⟨rfl, h03⟩ := upsetInt_eq_and_le_pair03 hnoW hu v hup
    exact fun x hx => Bool.and_eq_true _ _ |>.mpr ⟨h03 x hx, ih x hx⟩

private theorem acll_magma_sound {I At : Type*} [Preorder I] {sig : SDML I}
    (hsub : ∀ k, sig.f k ⊆ {.A1, .A2}) {mb : Fin 8 → Fin 8 → MagmaQ}
    (hu : isUnitalBang mb = true) (ha1 : holdsA1L mb = true) (ha2 : holdsA2R mb = true)
    (v : At → MagmaQ) {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (h : AcLL sig Γ C) :
    leQ (evalStruct mb v Γ) (evalForm mb v C) := by
  have hnoW : ∀ k, SubexpAxiom.W ∉ sig.f k := fun k hk => by
    rcases hsub k hk with h1 | h1 <;> cases h1
  have hnoC : ∀ k, SubexpAxiom.C ∉ sig.f k := fun k hk => by
    rcases hsub k hk with h1 | h1 <;> cases h1
  have hnoE : ∀ k, SubexpAxiom.E ∉ sig.f k := fun k hk => by
    rcases hsub k hk with h1 | h1 <;> cases h1
  induction h with
  | init A => exact leQ_refl _
  | tensorL Θ _ _ _ _ ih => exact step_ctx hu v Θ ih (leQ_refl _)
  | tensorR Γ Δ A B _ _ ih₁ ih₂ =>
    rw [evalStruct_merge hu]; exact mulQ_mono ih₁ ih₂
  | impRL Θ Δ A B _ _ _ ih₁ ih₂ =>
    refine step_ctx hu v Θ ih₂ ?_
    rw [evalTree_mergeRight hu]
    exact leQ_trans (mulQ_mono ih₁ (leQ_refl _)) ((mulQ_le_iff_impRQ mb _ _ _).mpr (leQ_refl _))
  | impRR Γ A B _ ih =>
    simp only [evalStruct, evalTree_mergeLeft hu, evalTree] at ih
    exact (mulQ_le_iff_impRQ mb _ _ _).mp ih
  | impLL Θ Δ A B _ _ _ ih₁ ih₂ =>
    refine step_ctx hu v Θ ih₂ ?_
    rw [evalTree_mergeLeft hu]
    exact leQ_trans (mulQ_mono (leQ_refl _) ih₁) ((mulQ_le_iff_impLQ mb _ _ _).mpr (leQ_refl _))
  | impLR Γ A B _ ih =>
    simp only [evalStruct, evalTree_mergeRight hu, evalTree] at ih
    exact (mulQ_le_iff_impLQ mb _ _ _).mp ih
  | oplusL Θ A B C _ _ ih₁ ih₂ =>
    simp only [evalStruct, evalTree_fill_oplus] at ih₁ ih₂ ⊢
    exact fun k hk => (Bool.or_eq_true _ _ |>.mp hk).elim (ih₁ k) (ih₂ k)
  | oplusR1 _ _ _ _ ih => exact fun k hk => Bool.or_eq_true _ _ |>.mpr (Or.inl (ih k hk))
  | oplusR2 _ _ _ _ ih => exact fun k hk => Bool.or_eq_true _ _ |>.mpr (Or.inr (ih k hk))
  | ampL1 Θ _ _ _ _ ih =>
    exact step_ctx hu v Θ ih (fun _ hk => (Bool.and_eq_true _ _ |>.mp hk).1)
  | ampL2 Θ _ _ _ _ ih =>
    exact step_ctx hu v Θ ih (fun _ hk => (Bool.and_eq_true _ _ |>.mp hk).2)
  | ampR _ _ _ _ _ ih₁ ih₂ =>
    exact fun k hk => Bool.and_eq_true _ _ |>.mpr ⟨ih₁ k hk, ih₂ k hk⟩
  | oneL Θ _ _ ih =>
    have hstep := evalStruct_fillStruct_mono hu v Θ
      (s₁ := some (.leaf (.one : IntForm I At))) (s₂ := none) (leQ_refl oneQ)
    rw [Ctx.fillStruct_some] at hstep
    exact leQ_trans hstep ih
  | oneR => exact leQ_refl _
  | topR _ => exact fun _ _ => rfl
  | prom hup _ ih => exact prom_magma_sound hnoW hu v hup ih
  | der Θ _ _ _ _ ih =>
    exact step_ctx hu v Θ ih (fun _ hk => (Bool.and_eq_true _ _ |>.mp hk).2)
  | bangW hax _ _ => obtain ⟨k, hk⟩ := exists_mem_of_allBangAx hax; exact (hnoW k hk).elim
  | bangC _ hax _ _ _ => obtain ⟨k, hk⟩ := exists_mem_of_allBangAx hax; exact (hnoC k hk).elim
  | bangE1 hax _ _ => obtain ⟨k, hk⟩ := exists_mem_of_allBangAx hax; exact (hnoE k hk).elim
  | bangE2 hax _ _ => obtain ⟨k, hk⟩ := exists_mem_of_allBangAx hax; exact (hnoE k hk).elim
  | @bangA1 Θ Δ₁ Δ₂ Δ₃ _ hax _ ih =>
    exact step_ctx hu v Θ ih
      (leQ_of_holdsA1L ha1 (evalTree mb v Δ₂) (evalTree mb v Δ₃)
        (evalTree_le_pair03_of_allBangAx hu v hax))
  | @bangA2 Θ Δ₁ Δ₂ Δ₃ _ hax _ ih =>
    exact step_ctx hu v Θ ih
      (leQ_of_holdsA2R ha2 (evalTree mb v Δ₁) (evalTree mb v Δ₂)
        (evalTree_le_pair03_of_allBangAx hu v hax))
  | cut Θ Δ A _ _ _ ih₁ ih₂ =>
    have hstep := evalStruct_fillStruct_mono hu v Θ (s₁ := Δ) (s₂ := some (.leaf A)) ih₁
    rw [Ctx.fillStruct_some] at hstep
    exact leQ_trans hstep ih₂

private theorem acllPlus_magma_sound {I At : Type*} [Preorder I] {sig : SDML I}
    (hnoW : ∀ k, SubexpAxiom.W ∉ sig.f k) (hnoC : ∀ k, SubexpAxiom.C ∉ sig.f k)
    (hnoE : ∀ k, SubexpAxiom.E ∉ sig.f k) {mb : Fin 8 → Fin 8 → MagmaQ}
    (hu : isUnitalBang mb = true)
    (hA1 : (∃ k, SubexpAxiom.A1 ∈ sig.f k) →
      holdsA1L mb = true ∧ holdsA1M mb = true ∧ holdsA1R mb = true)
    (hA2 : (∃ k, SubexpAxiom.A2 ∈ sig.f k) →
      holdsA2L mb = true ∧ holdsA2M mb = true ∧ holdsA2R mb = true)
    (v : At → MagmaQ) {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (h : AcLLPlus sig Γ C) :
    leQ (evalStruct mb v Γ) (evalForm mb v C) := by
  induction h with
  | init A => exact leQ_refl _
  | tensorL Θ _ _ _ _ ih => exact step_ctx hu v Θ ih (leQ_refl _)
  | tensorR Γ Δ A B _ _ ih₁ ih₂ =>
    rw [evalStruct_merge hu]; exact mulQ_mono ih₁ ih₂
  | impRL Θ Δ A B _ _ _ ih₁ ih₂ =>
    refine step_ctx hu v Θ ih₂ ?_
    rw [evalTree_mergeRight hu]
    exact leQ_trans (mulQ_mono ih₁ (leQ_refl _)) ((mulQ_le_iff_impRQ mb _ _ _).mpr (leQ_refl _))
  | impRR Γ A B _ ih =>
    simp only [evalStruct, evalTree_mergeLeft hu, evalTree] at ih
    exact (mulQ_le_iff_impRQ mb _ _ _).mp ih
  | impLL Θ Δ A B _ _ _ ih₁ ih₂ =>
    refine step_ctx hu v Θ ih₂ ?_
    rw [evalTree_mergeLeft hu]
    exact leQ_trans (mulQ_mono (leQ_refl _) ih₁) ((mulQ_le_iff_impLQ mb _ _ _).mpr (leQ_refl _))
  | impLR Γ A B _ ih =>
    simp only [evalStruct, evalTree_mergeRight hu, evalTree] at ih
    exact (mulQ_le_iff_impLQ mb _ _ _).mp ih
  | oplusL Θ A B C _ _ ih₁ ih₂ =>
    simp only [evalStruct, evalTree_fill_oplus] at ih₁ ih₂ ⊢
    exact fun k hk => (Bool.or_eq_true _ _ |>.mp hk).elim (ih₁ k) (ih₂ k)
  | oplusR1 _ _ _ _ ih => exact fun k hk => Bool.or_eq_true _ _ |>.mpr (Or.inl (ih k hk))
  | oplusR2 _ _ _ _ ih => exact fun k hk => Bool.or_eq_true _ _ |>.mpr (Or.inr (ih k hk))
  | ampL1 Θ _ _ _ _ ih =>
    exact step_ctx hu v Θ ih (fun _ hk => (Bool.and_eq_true _ _ |>.mp hk).1)
  | ampL2 Θ _ _ _ _ ih =>
    exact step_ctx hu v Θ ih (fun _ hk => (Bool.and_eq_true _ _ |>.mp hk).2)
  | ampR _ _ _ _ _ ih₁ ih₂ =>
    exact fun k hk => Bool.and_eq_true _ _ |>.mpr ⟨ih₁ k hk, ih₂ k hk⟩
  | oneL Θ _ _ ih =>
    have hstep := evalStruct_fillStruct_mono hu v Θ
      (s₁ := some (.leaf (.one : IntForm I At))) (s₂ := none) (leQ_refl oneQ)
    rw [Ctx.fillStruct_some] at hstep
    exact leQ_trans hstep ih
  | oneR => exact leQ_refl _
  | topR _ => exact fun _ _ => rfl
  | prom hup _ ih => exact prom_magma_sound hnoW hu v hup ih
  | der Θ _ _ _ _ ih =>
    exact step_ctx hu v Θ ih (fun _ hk => (Bool.and_eq_true _ _ |>.mp hk).2)
  | bangW hax _ _ => obtain ⟨k, hk⟩ := exists_mem_of_allBangAx hax; exact (hnoW k hk).elim
  | bangC _ hax _ _ _ => obtain ⟨k, hk⟩ := exists_mem_of_allBangAx hax; exact (hnoC k hk).elim
  | bangE1 hax _ _ => obtain ⟨k, hk⟩ := exists_mem_of_allBangAx hax; exact (hnoE k hk).elim
  | bangE2 hax _ _ => obtain ⟨k, hk⟩ := exists_mem_of_allBangAx hax; exact (hnoE k hk).elim
  | @bangA1L Θ Δ₁ Δ₂ Δ₃ _ hax _ ih =>
    exact step_ctx hu v Θ ih
      (leQ_of_holdsA1L (hA1 (exists_mem_of_allBangAx hax)).1 (evalTree mb v Δ₂) (evalTree mb v Δ₃)
        (evalTree_le_pair03_of_allBangAx hu v hax))
  | @bangA1M Θ Δ₁ Δ₂ Δ₃ _ hax _ ih =>
    exact step_ctx hu v Θ ih
      (leQ_of_holdsA1M (hA1 (exists_mem_of_allBangAx hax)).2.1
        (evalTree mb v Δ₁) (evalTree mb v Δ₃) (evalTree_le_pair03_of_allBangAx hu v hax))
  | @bangA1R Θ Δ₁ Δ₂ Δ₃ _ hax _ ih =>
    exact step_ctx hu v Θ ih
      (leQ_of_holdsA1R (hA1 (exists_mem_of_allBangAx hax)).2.2
        (evalTree mb v Δ₁) (evalTree mb v Δ₂) (evalTree_le_pair03_of_allBangAx hu v hax))
  | @bangA2L Θ Δ₁ Δ₂ Δ₃ _ hax _ ih =>
    exact step_ctx hu v Θ ih
      (leQ_of_holdsA2L (hA2 (exists_mem_of_allBangAx hax)).1 (evalTree mb v Δ₂) (evalTree mb v Δ₃)
        (evalTree_le_pair03_of_allBangAx hu v hax))
  | @bangA2M Θ Δ₁ Δ₂ Δ₃ _ hax _ ih =>
    exact step_ctx hu v Θ ih
      (leQ_of_holdsA2M (hA2 (exists_mem_of_allBangAx hax)).2.1
        (evalTree mb v Δ₁) (evalTree mb v Δ₃) (evalTree_le_pair03_of_allBangAx hu v hax))
  | @bangA2R Θ Δ₁ Δ₂ Δ₃ _ hax _ ih =>
    exact step_ctx hu v Θ ih
      (leQ_of_holdsA2R (hA2 (exists_mem_of_allBangAx hax)).2.2
        (evalTree mb v Δ₁) (evalTree mb v Δ₂) (evalTree_le_pair03_of_allBangAx hu v hax))
  | cut Θ Δ A _ _ _ ih₁ ih₂ =>
    have hstep := evalStruct_fillStruct_mono hu v Θ (s₁ := Δ) (s₂ := some (.leaf A)) ih₁
    rw [Ctx.fillStruct_some] at hstep
    exact leQ_trans hstep ih₂

/-- Base multiplication separating `a * (b * c) = {6, 7}` from `(a * b) * c = {6}` while
validating both `bangA1` and `bangA2` on `{0, 3}`. -/
private def mbRightConverse (i j : Fin 8) : MagmaQ :=
  if i == 0 then singleQ j
  else if j == 0 then singleQ i
  else if i == 1 && j == 2 then singleQ 4
  else if i == 2 && j == 3 then singleQ 5
  else if i == 4 && j == 3 then singleQ 6
  else if i == 1 && j == 5 then pairQ 6 7
  else fun _ => false

/-- Opposite base multiplication separating `(c * a) * b = {6, 7}` from `c * (a * b) = {6}` while
validating both `bangA1` and `bangA2` on `{0, 3}`. -/
private def mbLeftConverse (i j : Fin 8) : MagmaQ :=
  mbRightConverse j i

/-- Base multiplication separating `(a * b) * c = {6, 7}` from `a * (b * c) = {6}` while
validating all three left-associativity rules (`bangA1L`, `bangA1M`, `bangA1R`) on `{0, 3}`. -/
private def mbForward (i j : Fin 8) : MagmaQ :=
  if i == 0 then singleQ j
  else if j == 0 then singleQ i
  else if i == 1 && j == 2 then singleQ 4
  else if i == 2 && j == 3 then singleQ 5
  else if i == 4 && j == 3 then pairQ 6 7
  else if i == 1 && j == 5 then singleQ 6
  else fun _ => false

/-- Opposite base multiplication separating `c * (a * b) = {6, 7}` from `(c * a) * b = {6}` while
validating all three right-associativity rules (`bangA2L`, `bangA2M`, `bangA2R`) on `{0, 3}`. -/
private def mbLeftForward (i j : Fin 8) : MagmaQ :=
  mbForward j i

private def valABC : Fin 3 → MagmaQ
  | 0 => singleQ 1
  | 1 => singleQ 2
  | 2 => singleQ 3

private def valBAC : Fin 3 → MagmaQ
  | 0 => singleQ 2
  | 1 => singleQ 1
  | 2 => singleQ 3

private theorem mbRightConverse_unital : isUnitalBang mbRightConverse = true := by decide
private theorem mbRightConverse_a1L : holdsA1L mbRightConverse = true := by decide
private theorem mbRightConverse_a2R : holdsA2R mbRightConverse = true := by decide

private theorem mbLeftConverse_unital : isUnitalBang mbLeftConverse = true := by decide
private theorem mbLeftConverse_a1L : holdsA1L mbLeftConverse = true := by decide
private theorem mbLeftConverse_a2R : holdsA2R mbLeftConverse = true := by decide

private theorem mbForward_unital : isUnitalBang mbForward = true := by decide
private theorem mbForward_a1L : holdsA1L mbForward = true := by decide
private theorem mbForward_a1M : holdsA1M mbForward = true := by decide
private theorem mbForward_a1R : holdsA1R mbForward = true := by decide

private theorem mbLeftForward_unital : isUnitalBang mbLeftForward = true := by decide
private theorem mbLeftForward_a2L : holdsA2L mbLeftForward = true := by decide
private theorem mbLeftForward_a2M : holdsA2M mbLeftForward = true := by decide
private theorem mbLeftForward_a2R : holdsA2R mbLeftForward = true := by decide

private theorem refutes_assocConverse {I : Type*} (lbl : I) :
    evalForm mbRightConverse valABC
      (assocConverseFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) 0 = false := by
  change impRQ mbRightConverse
    (mulQ mbRightConverse (singleQ 1) (mulQ mbRightConverse (singleQ 2) (bangQ (singleQ 3))))
    (mulQ mbRightConverse (mulQ mbRightConverse (singleQ 1) (singleQ 2)) (bangQ (singleQ 3))) 0 =
    false
  decide

private theorem refutes_assocLeftConverse {I : Type*} (lbl : I) :
    evalForm mbLeftConverse valBAC
      (assocLeftConverseFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) 0 = false := by
  change impRQ mbLeftConverse
    (mulQ mbLeftConverse (mulQ mbLeftConverse (bangQ (singleQ 3)) (singleQ 2)) (singleQ 1))
    (mulQ mbLeftConverse (bangQ (singleQ 3)) (mulQ mbLeftConverse (singleQ 2) (singleQ 1))) 0 =
    false
  decide

private theorem refutes_assocForward {I : Type*} (lbl : I) :
    evalForm mbForward valABC
      (assocForwardFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) 0 = false := by
  change impRQ mbForward
    (mulQ mbForward (mulQ mbForward (singleQ 1) (singleQ 2)) (bangQ (singleQ 3)))
    (mulQ mbForward (singleQ 1) (mulQ mbForward (singleQ 2) (bangQ (singleQ 3)))) 0 =
    false
  decide

private theorem refutes_assocLeftForward {I : Type*} (lbl : I) :
    evalForm mbLeftForward valBAC
      (assocLeftForwardFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) 0 = false := by
  change impRQ mbLeftForward
    (mulQ mbLeftForward (bangQ (singleQ 3)) (mulQ mbLeftForward (singleQ 2) (singleQ 1)))
    (mulQ mbLeftForward (mulQ mbLeftForward (bangQ (singleQ 3)) (singleQ 2)) (singleQ 1)) 0 =
    false
  decide

end MagmaQuantale

/-! ### Unprovability and Associativity Incompleteness Theorems -/

section IncompletenessTheorems

variable {I : Type*} [Preorder I]

/-- When every subexponential label only licenses `SubexpAxiom.A1` (`∀ i, sig.f i ⊆ {.A1}`), the
forward right-associativity formula `assocForwardFormula lbl (.atom 0) (.atom 1) (.atom 2)` is
unprovable in `AcLLPlus sig` (even with `cut`). -/
theorem assocForward_not_provable_acllPlus (sig : SDML I) (hsub : ∀ i, sig.f i ⊆ {.A1})
    (lbl : I) :
    ¬ AcLLPlus sig none (assocForwardFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) := by
  intro h
  have hs := acllPlus_magma_sound
    (fun k hk => by cases hsub k hk) (fun k hk => by cases hsub k hk)
    (fun k hk => by cases hsub k hk) mbForward_unital
    (fun _ => ⟨mbForward_a1L, mbForward_a1M, mbForward_a1R⟩)
    (fun ⟨k, hk⟩ => by cases hsub k hk) valABC h 0 (by simp [evalStruct, oneQ, singleQ])
  rw [refutes_assocForward lbl] at hs
  exact Bool.noConfusion hs

/-- Specialization to the constant signature `SDML.const I {.A1}`: `assocForwardFormula` is
unprovable in `AcLLPlus (SDML.const I {.A1})` (and hence in `AcLL (SDML.const I {.A1})`). -/
theorem assocForward_not_provable_acllPlus_const_A1 (lbl : I) :
    ¬ AcLLPlus (SDML.const I {.A1}) none
        (assocForwardFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) :=
  assocForward_not_provable_acllPlus (SDML.const I {.A1}) (fun _ => by simp) lbl

/-- Classical unprovability: when `∀ i, sig.f i ⊆ {.A1}`, the classical translation of
`assocForwardFormula lbl (.atom 0) (.atom 1) (.atom 2)` is unprovable in `CacLL sig` (even with
`cut`). -/
theorem assocForward_translation_not_provable_cacll (sig : SDML I)
    (hsub : ∀ i, sig.f i ⊆ {.A1}) (lbl : I) :
    ¬ CacLL sig
        (translatedSequent none
          (assocForwardFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2))) :=
  fun h => assocForward_not_provable_acllPlus sig hsub lbl (acllPlus_of_cacll h)

/-- Specialization to `SDML.const I {.A1}`: the classical translation of `assocForwardFormula` is
unprovable in `CacLL (SDML.const I {.A1})`. -/
theorem assocForward_translation_not_provable_cacll_const_A1 (lbl : I) :
    ¬ CacLL (SDML.const I {.A1})
        (translatedSequent none
          (assocForwardFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2))) :=
  assocForward_translation_not_provable_cacll (SDML.const I {.A1}) (fun _ => by simp) lbl

/-- Symmetric unprovability: when `∀ i, sig.f i ⊆ {.A2}`, `assocLeftForwardFormula` over three
distinct atoms is unprovable in `AcLLPlus sig` (even with `cut`). -/
theorem assocLeftForward_not_provable_acllPlus (sig : SDML I) (hsub : ∀ i, sig.f i ⊆ {.A2})
    (lbl : I) :
    ¬ AcLLPlus sig none
        (assocLeftForwardFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) := by
  intro h
  have hs := acllPlus_magma_sound
    (fun k hk => by cases hsub k hk) (fun k hk => by cases hsub k hk)
    (fun k hk => by cases hsub k hk) mbLeftForward_unital
    (fun ⟨k, hk⟩ => by cases hsub k hk)
    (fun _ => ⟨mbLeftForward_a2L, mbLeftForward_a2M, mbLeftForward_a2R⟩)
    valBAC h 0 (by simp [evalStruct, oneQ, singleQ])
  rw [refutes_assocLeftForward lbl] at hs
  exact Bool.noConfusion hs

/-- For every signature `sig : SDML I` with `∀ i, sig.f i ⊆ {.A1, .A2}` (including signatures
where `lbl` licenses both `.A1` and `.A2`), the $(\mathsf{A2})$-converse formula
`assocConverseFormula lbl (.atom 0) (.atom 1) (.atom 2)` is unprovable in `AcLL sig` (even with
`cut`). -/
theorem assocConverse_not_provable_acll (sig : SDML I) (hsub : ∀ i, sig.f i ⊆ {.A1, .A2})
    (lbl : I) :
    ¬ AcLL sig none (assocConverseFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) := by
  intro h
  have hs := acll_magma_sound hsub mbRightConverse_unital mbRightConverse_a1L
    mbRightConverse_a2R valABC h 0 (by simp [evalStruct, oneQ, singleQ])
  rw [refutes_assocConverse lbl] at hs
  exact Bool.noConfusion hs

/-- Cut-free corollary: `assocConverseFormula` over three distinct atoms is unprovable in
`AcLLCutFree sig` whenever `∀ i, sig.f i ⊆ {.A1, .A2}`. -/
theorem assocConverse_not_provable_acllCutFree (sig : SDML I) (hsub : ∀ i, sig.f i ⊆ {.A1, .A2})
    (lbl : I) :
    ¬ AcLLCutFree sig none
        (assocConverseFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) :=
  fun h => assocConverse_not_provable_acll sig hsub lbl h.toAcLL

/-- Symmetric $(\mathsf{A1})$-converse unprovability: for every signature `sig : SDML I` with
`∀ i, sig.f i ⊆ {.A1, .A2}`, `assocLeftConverseFormula lbl (.atom 0) (.atom 1) (.atom 2)` is
unprovable in `AcLL sig` (even with `cut`). -/
theorem assocLeftConverse_not_provable_acll (sig : SDML I) (hsub : ∀ i, sig.f i ⊆ {.A1, .A2})
    (lbl : I) :
    ¬ AcLL sig none
        (assocLeftConverseFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) := by
  intro h
  have hs := acll_magma_sound hsub mbLeftConverse_unital mbLeftConverse_a1L
    mbLeftConverse_a2R valBAC h 0 (by simp [evalStruct, oneQ, singleQ])
  rw [refutes_assocLeftConverse lbl] at hs
  exact Bool.noConfusion hs

/-- Explicit $(\mathsf{A2})$-converse incompleteness of `AcLL sig` relative to `CacLLCutFree sig`
and `AcLLPlusCutFree sig` whenever `∀ i, sig.f i ⊆ {.A1, .A2}` and `SubexpAxiom.A1 ∈ sig.f lbl`. -/
theorem acll_incomplete_assocConverse (sig : SDML I) (hsub : ∀ i, sig.f i ⊆ {.A1, .A2})
    {lbl : I} (hA1 : SubexpAxiom.A1 ∈ sig.f lbl) :
    CacLLCutFree sig
      (translatedSequent none
        (assocConverseFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2))) ∧
    AcLLPlusCutFree sig none
      (assocConverseFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) ∧
    ¬ AcLL sig none
      (assocConverseFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) :=
  ⟨assocConverse_translation_provable_cacll sig hA1 _ _ _,
    assocConverse_provable_acllPlus sig hA1 _ _ _,
    assocConverse_not_provable_acll sig hsub lbl⟩

/-- Unconditional concrete specialization on `SDML.const I {.A1, .A2}`: even when `lbl` licenses
both `.A1` and `.A2`, `assocConverseFormula` is cut-free provable after translation in
`CacLLCutFree` (and in `AcLLPlusCutFree`), yet unprovable in `AcLL` with `cut`. -/
theorem acll_incomplete_const_A1_A2 (lbl : I) :
    CacLLCutFree (SDML.const I {.A1, .A2})
      (translatedSequent none
        (assocConverseFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2))) ∧
    AcLLPlusCutFree (SDML.const I {.A1, .A2}) none
      (assocConverseFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) ∧
    ¬ AcLL (SDML.const I {.A1, .A2}) none
      (assocConverseFormula lbl (.atom (0 : Fin 3)) (.atom 1) (.atom 2)) :=
  acll_incomplete_assocConverse (SDML.const I {.A1, .A2}) (fun _ => by simp)
    (by rw [SDML.const_f]; exact Or.inl rfl)

/-- Combined associativity incompleteness of `AcLL sig`: for every signature `sig : SDML I` with
`∀ i, sig.f i ⊆ {.A1, .A2}` in which at least one label `lbl` licenses associativity
(`SubexpAxiom.A1 ∈ sig.f lbl ∨ SubexpAxiom.A2 ∈ sig.f lbl`), there exists an intuitionistic
formula over three atoms whose classical translation is cut-free provable in `CacLLCutFree sig`
(and which is cut-free provable in `AcLLPlusCutFree sig`), yet is unprovable in `AcLL sig` even
with `cut`. -/
theorem acll_incomplete_with_assoc (sig : SDML I) (hsub : ∀ i, sig.f i ⊆ {.A1, .A2})
    {lbl : I} (hassoc : SubexpAxiom.A1 ∈ sig.f lbl ∨ SubexpAxiom.A2 ∈ sig.f lbl) :
    ∃ F : IntForm I (Fin 3),
      CacLLCutFree sig (translatedSequent none F) ∧
        AcLLPlusCutFree sig none F ∧ ¬ AcLL sig none F := by
  rcases hassoc with hA1 | hA2
  · exact ⟨assocConverseFormula lbl (.atom 0) (.atom 1) (.atom 2),
      acll_incomplete_assocConverse sig hsub hA1⟩
  · exact ⟨assocLeftConverseFormula lbl (.atom 0) (.atom 1) (.atom 2),
      assocLeftConverse_translation_provable_cacll sig hA2 _ _ _,
      assocLeftConverse_provable_acllPlus sig hA2 _ _ _,
      assocLeftConverse_not_provable_acll sig hsub lbl⟩

end IncompletenessTheorems

/-! ### Syntactic and Translation Bridge `IntForm → IntFormZero` -/

namespace IntForm

variable {I At : Type*}

/-- Canonical syntactic inclusion of `0`-free intuitionistic formulas `IntForm I At` into the
extended grammar `IntFormZero I At`. -/
def toZero : IntForm I At → IntFormZero I At
  | .atom p => .atom p
  | .tensor A B => .tensor A.toZero B.toZero
  | .impR A B => .impR A.toZero B.toZero
  | .impL B A => .impL B.toZero A.toZero
  | .amp A B => .amp A.toZero B.toZero
  | .oplus A B => .oplus A.toZero B.toZero
  | .bang i A => .bang i A.toZero
  | .one => .one
  | .top => .top

@[simp] theorem toZero_atom (p : At) : (atom p : IntForm I At).toZero = .atom p := by rfl
@[simp] theorem toZero_tensor (A B : IntForm I At) :
    (tensor A B).toZero = .tensor A.toZero B.toZero := by rfl
@[simp] theorem toZero_impR (A B : IntForm I At) :
    (impR A B).toZero = .impR A.toZero B.toZero := by rfl
@[simp] theorem toZero_impL (B A : IntForm I At) :
    (impL B A).toZero = .impL B.toZero A.toZero := by rfl
@[simp] theorem toZero_amp (A B : IntForm I At) :
    (amp A B).toZero = .amp A.toZero B.toZero := by rfl
@[simp] theorem toZero_oplus (A B : IntForm I At) :
    (oplus A B).toZero = .oplus A.toZero B.toZero := by rfl
@[simp] theorem toZero_bang (i : I) (A : IntForm I At) :
    (bang i A).toZero = .bang i A.toZero := by rfl
@[simp] theorem toZero_one : (one : IntForm I At).toZero = .one := by rfl
@[simp] theorem toZero_top : (top : IntForm I At).toZero = .top := by rfl

/-- Injectivity of the formula inclusion `IntForm.toZero`. -/
@[simp] theorem toZero_inj {A B : IntForm I At} : A.toZero = B.toZero ↔ A = B := by
  refine ⟨?_, fun h => h ▸ rfl⟩
  induction A generalizing B <;> cases B <;> simp <;> grind

/-- Positive classical translation commutes with `IntForm.toZero`. -/
@[simp] theorem trans_toZero (A : IntForm I At) : A.toZero.trans = A.trans := by
  induction A <;> simp [*]

/-- Negative classical translation commutes with `IntForm.toZero`. -/
theorem ntrans_toZero (A : IntForm I At) : A.toZero.ntrans = A.ntrans := by
  rw [IntFormZero.ntrans_def, trans_toZero, IntForm.neg_trans]

end IntForm

section ToZeroBridge

variable {I At : Type*}

/-- Negative tree translation `ntransZeroTree` commutes with `IntForm.toZero`. -/
@[simp] theorem ntransZeroTree_map_toZero (Γ : BinTree (IntForm I At)) :
    ntransZeroTree (Γ.map IntForm.toZero) = ntransTree Γ := by
  induction Γ <;> simp [*]

/-- Negative structure translation `ntransZeroStruct` commutes with `IntForm.toZero`. -/
@[simp] theorem ntransZeroStruct_map_toZero (Γ : Struct (IntForm I At)) :
    ntransZeroStruct (Struct.map IntForm.toZero Γ) = ntransStruct Γ := by
  cases Γ <;> simp

/-- Sequent translation `translatedSequentZero` commutes with `IntForm.toZero`. -/
@[simp] theorem translatedSequentZero_map_toZero (Γ : Struct (IntForm I At)) (C : IntForm I At) :
    translatedSequentZero (Struct.map IntForm.toZero Γ) C.toZero = translatedSequent Γ C := by
  cases Γ <;> simp

end ToZeroBridge

section ToZeroSubexp

variable {I At : Type*} [Preorder I]

/-- `AllBangAxZero` on a `toZero`-mapped tree coincides with `AllBangAx`. -/
@[simp] theorem AllBangAxZero_map_toZero_iff (sig : SDML I) (ax : SubexpAxiom)
    (Δ : BinTree (IntForm I At)) :
    AllBangAxZero sig ax (Δ.map IntForm.toZero) ↔ AllBangAx sig ax Δ := by
  rw [allBangAxZero_iff_allQuestAx, ntransZeroTree_map_toZero, AllQuestAx_ntransTree_iff]

/-- `AllBangAxZeroStruct` on a `toZero`-mapped structure coincides with `AllBangAxStruct`. -/
@[simp] theorem AllBangAxZeroStruct_map_toZero_iff (sig : SDML I) (ax : SubexpAxiom)
    (s : Struct (IntForm I At)) :
    AllBangAxZeroStruct sig ax (Struct.map IntForm.toZero s) ↔ AllBangAxStruct sig ax s := by
  cases s <;> simp

/-- Under negative classical structure translation, `upsetIntZero` on a `toZero`-mapped tree
coincides with `upsetInt`. -/
theorem upsetIntZero_map_toZero_map_ntrans (sig : SDML I) (i : I)
    (Γ : BinTree (IntForm I At)) :
    (upsetIntZero sig i (Γ.map IntForm.toZero)).map ntransZeroStruct =
      (upsetInt sig i Γ).map ntransStruct := by
  calc (upsetIntZero sig i (Γ.map IntForm.toZero)).map ntransZeroStruct
      = upsetClassical sig i (ntransZeroTree (Γ.map IntForm.toZero)) :=
        (upsetClassical_ntransZeroTree i (Γ.map IntForm.toZero)).symm
    _ = upsetClassical sig i (ntransTree Γ) := by rw [ntransZeroTree_map_toZero]
    _ = (upsetInt sig i Γ).map ntransStruct := upsetClassical_ntransTree sig i Γ

/-- Definedness of `upsetIntZero` on a `toZero`-mapped tree coincides with `upsetInt`. -/
@[simp] theorem upsetIntZero_map_toZero_eq_none_iff (sig : SDML I) (i : I)
    (Γ : BinTree (IntForm I At)) :
    upsetIntZero sig i (Γ.map IntForm.toZero) = none ↔ upsetInt sig i Γ = none := by
  have h := Bool.eq_iff_iff.mp
    (congrArg Option.isNone (upsetIntZero_map_toZero_map_ntrans sig i Γ))
  simpa [Option.isNone_iff_eq_none] using h

/-- Definedness of `upsetIntZeroStruct` on a `toZero`-mapped structure coincides with
`upsetIntStruct`. -/
@[simp] theorem upsetIntZeroStruct_map_toZero_eq_none_iff (sig : SDML I) (i : I)
    (s : Struct (IntForm I At)) :
    upsetIntZeroStruct sig i (Struct.map IntForm.toZero s) = none ↔
      upsetIntStruct sig i s = none := by
  cases s <;> simp

/-- Cut-free derivations in `AcLLPlusCutFree` translate via `IntForm.toZero` to cut-free
derivations in `CacLLCutFree`. -/
theorem acllPlusCutFree_translatedSequentZero_provable {sig : SDML I}
    {Γ : Struct (IntForm I At)} {C : IntForm I At} (h : AcLLPlusCutFree sig Γ C) :
    CacLLCutFree sig (translatedSequentZero (Struct.map IntForm.toZero Γ) C.toZero) := by
  rw [translatedSequentZero_map_toZero]
  exact acllPlusCutFree_soundness h

/-- Derivations in `AcLLPlus` (with `cut`) translate via `IntForm.toZero` to derivations in
`CacLL`. -/
theorem acllPlus_translatedSequentZero_provable {sig : SDML I}
    {Γ : Struct (IntForm I At)} {C : IntForm I At} (h : AcLLPlus sig Γ C) :
    CacLL sig (translatedSequentZero (Struct.map IntForm.toZero Γ) C.toZero) := by
  rw [translatedSequentZero_map_toZero]
  exact acllPlus_soundness h

end ToZeroSubexp

end Papers.arxiv_2307_03059
