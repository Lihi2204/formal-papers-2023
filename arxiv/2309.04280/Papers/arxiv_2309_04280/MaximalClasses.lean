module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dávid Gégény, Sándor Radeleczki, "On the
   lattice of fuzzy rough sets", arXiv:2309.04280 (v1), https://arxiv.org/abs/2309.04280.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04280.EquivalenceClasses
import Mathlib.Data.Finset.Max

/-!
# Further Properties of $E(F)$ and $\varepsilon(G)$ Classes (`arXiv:2309.04280v1`, §6)

This module formalizes Section 6 of Gégény and Radeleczki
(`arXiv:2309.04280v1`) under Condition `(C)` (`IsConditionC T J N`, where $T = \min$, $N$ is an
involutive fuzzy negation, and $J(x, y) = \max(N(x), y)$) and a fuzzy similarity relation $\theta$:

1. **Proposition 6.1**: exact order-theoretic characterizations of maximal
   $E(F)$ classes and maximal $\varepsilon(G)$ classes for nonempty subsets of $U$.
2. **Lemma 6.2**: cross-transfer of quasiorder relations $(x, z) \in R(F)
   \implies (y, z) \in \varrho(G)$ (and its dual) across intersecting $E(F)$ and $\varepsilon(G)$
   classes when $(x, y) \notin R(F)$ (resp. $(x, y) \notin \varrho(G)$).
3. **Corollary 6.3**: dichotomy and maximality-transfer criteria between
   intersecting $E(F)$ and $\varepsilon(G)$ classes when one class is maximal.
4. **Proposition 6.4**: pointwise exactness $\overline{\theta}_T(h)(a)
   = h(a)$ and $\underline{\theta}_J(h)(b) = h(b)$ at singleton maximal classes over a finite-range
   similarity relation $\theta$.

Both fixed-point formulations (`_of_fix`, assuming $\overline{\theta}_T(F) = F$ or
$\underline{\theta}_J(G) = G$, needed directly in Section 7 Corollary 7.3 and Theorem 7.4) and
paper-binder formulations ($F = \overline{\theta}_T(f)$, $G = \underline{\theta}_J(g)$) are
provided throughout.

## Main declarations

- `Papers.arxiv_2309_04280.isMaxUpperClass_iff_conditionC_of_fix`,
  `Papers.arxiv_2309_04280.isMaxUpperClass_iff_conditionC`,
  `Papers.arxiv_2309_04280.isMaxLowerClass_iff_conditionC_of_fix`,
  `Papers.arxiv_2309_04280.isMaxLowerClass_iff_conditionC`.
- `Papers.arxiv_2309_04280.outer_lowerQuasiorder_of_not_upperQuasiorder_of_fix`,
  `Papers.arxiv_2309_04280.outer_lowerQuasiorder_of_not_upperQuasiorder`,
  `Papers.arxiv_2309_04280.outer_upperQuasiorder_of_not_lowerQuasiorder_of_fix`,
  `Papers.arxiv_2309_04280.outer_upperQuasiorder_of_not_lowerQuasiorder`.
- `Papers.arxiv_2309_04280.maxLowerClass_forall_upperQuasiorder_or_subset_of_fix`,
  `Papers.arxiv_2309_04280.maxLowerClass_forall_upperQuasiorder_or_subset`,
  `Papers.arxiv_2309_04280.isMaxUpperClass_of_ssubset_maxLowerClass_of_fix`,
  `Papers.arxiv_2309_04280.isMaxUpperClass_of_ssubset_maxLowerClass`,
  `Papers.arxiv_2309_04280.maxUpperClass_forall_lowerQuasiorder_or_subset_of_fix`,
  `Papers.arxiv_2309_04280.maxUpperClass_forall_lowerQuasiorder_or_subset`,
  `Papers.arxiv_2309_04280.isMaxLowerClass_of_ssubset_maxUpperClass_of_fix`,
  `Papers.arxiv_2309_04280.isMaxLowerClass_of_ssubset_maxUpperClass`.
- `Papers.arxiv_2309_04280.fuzzyUpperApprox_apply_eq_of_isMaxUpperClass_singleton_of_fix`,
  `Papers.arxiv_2309_04280.fuzzyUpperApprox_apply_eq_of_isMaxUpperClass_singleton`,
  `Papers.arxiv_2309_04280.fuzzyLowerApprox_apply_eq_of_isMaxLowerClass_singleton_of_fix`,
  `Papers.arxiv_2309_04280.fuzzyLowerApprox_apply_eq_of_isMaxLowerClass_singleton`.

## Source correspondence

- `rough.tex` (`arXiv:2309.04280v1`):
  - Lines 1207–1236: Proposition 6.1(i)–(ii).
  - Lines 1238–1271: Lemma 6.2(i)–(ii).
  - Lines 1273–1320: Corollary 6.3(i)–(iv).
  - Lines 1322–1363: Proposition 6.4(i)–(ii).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_04280

open FuzzyRoughSet
open scoped unitInterval

section DualityHelpers

variable {U : Type*}

private lemma fuzzyLowerApprox_neg_eq_of_fix {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} {F : U → I} (hF : fuzzyUpperApprox T θ F = F) :
    fuzzyLowerApprox J θ (fun x ↦ N (F x)) = fun x ↦ N (F x) := by
  have key := hC.isConditionD.neg_fuzzyUpperApprox θ F
  rw [hC.naturalNegation_eq, hF] at key
  exact key.symm

private lemma fuzzyUpperApprox_neg_eq_of_fix {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} {G : U → I} (hG : fuzzyLowerApprox J θ G = G) :
    fuzzyUpperApprox T θ (fun x ↦ N (G x)) = fun x ↦ N (G x) := by
  have key := hC.isConditionD.neg_fuzzyLowerApprox θ G
  rw [hC.naturalNegation_eq, hG] at key
  exact key.symm

private lemma upperQuasiorder_eq_lowerQuasiorder_of_conditionC {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) (θ : U → U → I) (F : U → I) :
    upperQuasiorder T θ F = lowerQuasiorder J θ (fun x ↦ N (F x)) := by
  rw [upperQuasiorder_eq_lowerQuasiorder_neg hC.isConditionID
    hC.isConditionD.involutive_naturalNegation θ F, hC.naturalNegation_eq]

private lemma lowerQuasiorder_eq_upperQuasiorder_of_conditionC {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) (θ : U → U → I) (G : U → I) :
    lowerQuasiorder J θ G = upperQuasiorder T θ (fun x ↦ N (G x)) := by
  rw [lowerQuasiorder_eq_upperQuasiorder_neg hC.isConditionID
    hC.isConditionD.involutive_naturalNegation θ G, hC.naturalNegation_eq]

private lemma upperClasses_eq_lowerClasses_of_conditionC {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) (θ : U → U → I) (F : U → I) :
    upperClasses T θ F = lowerClasses J θ (fun x ↦ N (F x)) := by
  rw [upperClasses_eq_lowerClasses_neg hC.isConditionID
    hC.isConditionD.involutive_naturalNegation θ F, hC.naturalNegation_eq]

private lemma lowerClasses_eq_upperClasses_of_conditionC {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) (θ : U → U → I) (G : U → I) :
    lowerClasses J θ G = upperClasses T θ (fun x ↦ N (G x)) := by
  rw [lowerClasses_eq_upperClasses_neg hC.isConditionID
    hC.isConditionD.involutive_naturalNegation θ G, hC.naturalNegation_eq]

private lemma isMaxUpperClass_iff_isMaxLowerClass_of_conditionC {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) (θ : U → U → I) (F : U → I) (E : Set U) :
    IsMaxUpperClass T θ F E ↔ IsMaxLowerClass J θ (fun x ↦ N (F x)) E := by
  rw [isMaxUpperClass_iff_isMaxLowerClass_neg hC.isConditionID
    hC.isConditionD.involutive_naturalNegation θ F E, hC.naturalNegation_eq]

end DualityHelpers

section Proposition61

variable {U : Type*}

/-- Fixed-point form of Proposition 6.1(i) (`\label{prop:maxiff}`, `rough.tex:1209–1211`): under
Condition `(C)` and a similarity relation $\theta$, for $\overline{\theta}_T(F) = F$, a nonempty
subset $E \subseteq U$ is a maximal $E(F)$ class iff $F(a) = F(b) \le \theta(a, b)$ and
$\theta(a, z) < F(a)$ hold for all $a, b \in E$ and $z \notin E$. -/
theorem isMaxUpperClass_iff_conditionC_of_fix {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ) {F : U → I}
    (hF : fuzzyUpperApprox T θ F = F) {E : Set U} (hE : E.Nonempty) :
    IsMaxUpperClass T θ F E ↔
      (∀ a ∈ E, ∀ b ∈ E, F a = F b ∧ F b ≤ θ a b) ∧
        (∀ a ∈ E, ∀ z ∉ E, θ a z < F a) := by
  have hp := isPreorder_upperQuasiorder_of_fix T (hθ.isTQuasiorder T) hF
  refine ⟨fun hmax ↦ ⟨fun a ha b hb ↦ ?_, fun a ha z hz ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rcases upperClass_eq_and_le_rel_of_fix T (hθ.isTSimilarity T) hF
      (isMaxUpperClass_iff.mp hmax).1 ha hb with ⟨heq, hle⟩
    exact ⟨heq, heq.symm.trans_le hle⟩
  · exact (not_upperQuasiorder_iff_lt_of_conditionC hC hθ hF).mp
      ((isMaxUpperClass_iff_forall_notMem hp (isMaxUpperClass_iff.mp hmax).1).mp hmax a ha z hz)
  · rcases hE with ⟨a₀, ha₀⟩
    have hE_eq : upperClass T θ F a₀ = E := by
      ext x
      rw [mem_upperClass_iff, upperEquiv_iff]
      refine ⟨fun ⟨ha₀x, _⟩ ↦ ?_, fun hx ↦ ?_⟩
      · by_contra hxnot
        exact (h2 a₀ ha₀ x hxnot).not_ge (upperQuasiorder_le_rel T ha₀x)
      · rcases h1 a₀ ha₀ x hx with ⟨heq1, hle1⟩
        rcases h1 x hx a₀ ha₀ with ⟨heq2, hle2⟩
        exact ⟨(upperQuasiorder_iff_le_of_conditionC hC hθ hF).mpr (heq1.trans_le hle1),
          (upperQuasiorder_iff_le_of_conditionC hC hθ hF).mpr (heq2.trans_le hle2)⟩
    have hEmem : E ∈ upperClasses T θ F := mem_upperClasses_iff.mpr ⟨a₀, hE_eq⟩
    exact (isMaxUpperClass_iff_forall_notMem hp hEmem).mpr fun a ha z hz ↦
      (not_upperQuasiorder_iff_lt_of_conditionC hC hθ hF).mpr (h2 a ha z hz)

/-- Proposition 6.1(i) (`\label{prop:maxiff}`, `rough.tex:1209–1211`): under Condition `(C)` and a
similarity relation $\theta$, for $F = \overline{\theta}_T(f)$, a nonempty subset $E \subseteq U$
is a maximal $E(F)$ class iff $F(a) = F(b) \le \theta(a, b)$ and $\theta(a, z) < F(a)$ hold for
all $a, b \in E$ and $z \notin E$. -/
theorem isMaxUpperClass_iff_conditionC {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ) {f F : U → I}
    (hF : F = fuzzyUpperApprox T θ f) {E : Set U} (hE : E.Nonempty) :
    IsMaxUpperClass T θ F E ↔
      (∀ a ∈ E, ∀ b ∈ E, F a = F b ∧ F b ≤ θ a b) ∧
        (∀ a ∈ E, ∀ z ∉ E, θ a z < F a) :=
  isMaxUpperClass_iff_conditionC_of_fix hC hθ
    (hF ▸ hC.isConditionID.fuzzyUpperApprox_idem (hθ.isTQuasiorder T) f) hE

/-- Fixed-point form of Proposition 6.1(ii) (`\label{prop:maxiff}`, `rough.tex:1213–1215`): under
Condition `(C)` and a similarity relation $\theta$, for $\underline{\theta}_J(G) = G$, a nonempty
subset $\mathcal{E} \subseteq U$ is a maximal $\varepsilon(G)$ class iff
$N(\theta(a, b)) \le G(a) = G(b)$ and $G(a) < N(\theta(a, z))$ hold for all $a, b \in \mathcal{E}$
and $z \notin \mathcal{E}$. -/
theorem isMaxLowerClass_iff_conditionC_of_fix {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ) {G : U → I}
    (hG : fuzzyLowerApprox J θ G = G) {ℰ : Set U} (hℰ : ℰ.Nonempty) :
    IsMaxLowerClass J θ G ℰ ↔
      (∀ a ∈ ℰ, ∀ b ∈ ℰ, N (θ a b) ≤ G a ∧ G a = G b) ∧
        (∀ a ∈ ℰ, ∀ z ∉ ℰ, G a < N (θ a z)) := by
  have hp := isPreorder_lowerQuasiorder_of_fix hC.isConditionID (hθ.isTQuasiorder T) hG
  refine ⟨fun hmax ↦ ⟨fun a ha b hb ↦ ?_, fun a ha z hz ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rcases lowerClass_eq_and_neg_rel_le_of_fix hC.isConditionID (hθ.isTSimilarity T) hG
      (isMaxLowerClass_iff.mp hmax).1 ha hb with ⟨heq, hle⟩
    rw [hC.naturalNegation_eq] at hle
    exact ⟨hle, heq⟩
  · exact (not_lowerQuasiorder_iff_lt_neg_of_conditionC hC hθ hG).mp
      ((isMaxLowerClass_iff_forall_notMem hp (isMaxLowerClass_iff.mp hmax).1).mp hmax a ha z hz)
  · rcases hℰ with ⟨a₀, ha₀⟩
    have hℰ_eq : lowerClass J θ G a₀ = ℰ := by
      ext x
      rw [mem_lowerClass_iff, lowerEquiv_iff]
      refine ⟨fun ⟨ha₀x, _⟩ ↦ ?_, fun hx ↦ ?_⟩
      · by_contra hxnot
        exact (h2 a₀ ha₀ x hxnot).not_ge
          ((lowerQuasiorder_iff_ge_neg_of_conditionC hC hθ hG).mp ha₀x)
      · exact ⟨(lowerQuasiorder_iff_ge_neg_of_conditionC hC hθ hG).mpr (h1 a₀ ha₀ x hx).1,
          (lowerQuasiorder_iff_ge_neg_of_conditionC hC hθ hG).mpr (h1 x hx a₀ ha₀).1⟩
    have hℰmem : ℰ ∈ lowerClasses J θ G := mem_lowerClasses_iff.mpr ⟨a₀, hℰ_eq⟩
    exact (isMaxLowerClass_iff_forall_notMem hp hℰmem).mpr fun a ha z hz ↦
      (not_lowerQuasiorder_iff_lt_neg_of_conditionC hC hθ hG).mpr (h2 a ha z hz)

/-- Proposition 6.1(ii) (`\label{prop:maxiff}`, `rough.tex:1213–1215`): under Condition `(C)` and a
similarity relation $\theta$, for $G = \underline{\theta}_J(g)$, a nonempty subset
$\mathcal{E} \subseteq U$ is a maximal $\varepsilon(G)$ class iff
$N(\theta(a, b)) \le G(a) = G(b)$ and $G(a) < N(\theta(a, z))$ hold for all $a, b \in \mathcal{E}$
and $z \notin \mathcal{E}$. -/
theorem isMaxLowerClass_iff_conditionC {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ) {g G : U → I}
    (hG : G = fuzzyLowerApprox J θ g) {ℰ : Set U} (hℰ : ℰ.Nonempty) :
    IsMaxLowerClass J θ G ℰ ↔
      (∀ a ∈ ℰ, ∀ b ∈ ℰ, N (θ a b) ≤ G a ∧ G a = G b) ∧
        (∀ a ∈ ℰ, ∀ z ∉ ℰ, G a < N (θ a z)) :=
  isMaxLowerClass_iff_conditionC_of_fix hC hθ
    (hG ▸ hC.isConditionID.fuzzyLowerApprox_idem (hθ.isTQuasiorder T) g) hℰ

end Proposition61

section Lemma62AndCorollary63

variable {U : Type*}

/-- Fixed-point form of Lemma 6.2(i) (`\label{lem:outer}`, `rough.tex:1245–1247`): under Condition
`(C)` and a similarity relation $\theta$, if $E \in U / E(F)$ and $\mathcal{E} \in U /
\varepsilon(G)$ intersect and $(x, y) \notin R(F)$ for $x \in E$ and $y \in \mathcal{E}$, then
$(x, z) \in R(F)$ implies $(y, z) \in \varrho(G)$ for every $z \in U$ (in particular for
$z \notin E \cup \mathcal{E}$). -/
theorem outer_lowerQuasiorder_of_not_upperQuasiorder_of_fix {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {F G : U → I} (hF : fuzzyUpperApprox T θ F = F) (hG : fuzzyLowerApprox J θ G = G)
    {E ℰ : Set U} (hE : E ∈ upperClasses T θ F) (hℰ : ℰ ∈ lowerClasses J θ G)
    (hinter : (E ∩ ℰ).Nonempty) {x y z : U} (hx : x ∈ E) (hy : y ∈ ℰ)
    (hnxy : ¬ upperQuasiorder T θ F x y) (hxz : upperQuasiorder T θ F x z) :
    lowerQuasiorder J θ G y z := by
  rcases hinter with ⟨a, haE, haℰ⟩
  have hpF := isPreorder_upperQuasiorder_of_fix T (hθ.isTQuasiorder T) hF
  have hpG := isPreorder_lowerQuasiorder_of_fix hC.isConditionID (hθ.isTQuasiorder T) hG
  have ha_memE : a ∈ upperClass T θ F x := (upperClass_eq_of_mem hpF hE hx).symm ▸ haE
  rcases upperEquiv_iff.mp (mem_upperClass_iff.mp ha_memE) with ⟨hxa, hax⟩
  have hnay : ¬ upperQuasiorder T θ F a y := fun hay ↦ hnxy (hpF.trans x a y hxa hay)
  have hlt_ay : θ a y < F a := (not_upperQuasiorder_iff_lt_of_conditionC hC hθ hF).mp hnay
  have haz : upperQuasiorder T θ F a z := hpF.trans a x z hax hxz
  have hle_az : F a ≤ θ a z := upperQuasiorder_le_rel T haz
  have hy_memℰ : y ∈ lowerClass J θ G a := (lowerClass_eq_of_mem hpG hℰ haℰ).symm ▸ hy
  rcases lowerEquiv_iff.mp (mem_lowerClass_iff.mp hy_memℰ) with ⟨hayG, hyaG⟩
  have hle_Ga : N (θ a y) ≤ G a := (lowerQuasiorder_iff_ge_neg_of_conditionC hC hθ hG).mp hayG
  have hazG : lowerQuasiorder J θ G a z :=
    (lowerQuasiorder_iff_ge_neg_of_conditionC hC hθ hG).mpr
      ((N.antitone (hlt_ay.le.trans hle_az)).trans hle_Ga)
  exact hpG.trans y a z hyaG hazG

/-- Lemma 6.2(i) (`\label{lem:outer}`, `rough.tex:1245–1247`): for $F = \overline{\theta}_T(f)$,
$G = \underline{\theta}_J(g)$, and intersecting classes $E \in U / E(F)$ and
$\mathcal{E} \in U / \varepsilon(G)$, if $(x, y) \notin R(F)$ for $x \in E$ and $y \in \mathcal{E}$,
then $(x, z) \in R(F)$ implies $(y, z) \in \varrho(G)$ for every $z \in U$ (in particular for
$z \notin E \cup \mathcal{E}$). -/
theorem outer_lowerQuasiorder_of_not_upperQuasiorder {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {f g F G : U → I} (hF : F = fuzzyUpperApprox T θ f) (hG : G = fuzzyLowerApprox J θ g)
    {E ℰ : Set U} (hE : E ∈ upperClasses T θ F) (hℰ : ℰ ∈ lowerClasses J θ G)
    (hinter : (E ∩ ℰ).Nonempty) {x y z : U} (hx : x ∈ E) (hy : y ∈ ℰ)
    (hnxy : ¬ upperQuasiorder T θ F x y) (hxz : upperQuasiorder T θ F x z) :
    lowerQuasiorder J θ G y z :=
  outer_lowerQuasiorder_of_not_upperQuasiorder_of_fix hC hθ
    (hF ▸ hC.isConditionID.fuzzyUpperApprox_idem (hθ.isTQuasiorder T) f)
    (hG ▸ hC.isConditionID.fuzzyLowerApprox_idem (hθ.isTQuasiorder T) g)
    hE hℰ hinter hx hy hnxy hxz

/-- Fixed-point form of Lemma 6.2(ii) (`\label{lem:outer}`, `rough.tex:1249–1251`): under Condition
`(C)` and a similarity relation $\theta$, if $E \in U / E(F)$ and $\mathcal{E} \in U /
\varepsilon(G)$ intersect and $(x, y) \notin \varrho(G)$ for $x \in \mathcal{E}$ and $y \in E$,
then $(x, z) \in \varrho(G)$ implies $(y, z) \in R(F)$ for every $z \in U$ (in particular for
$z \notin E \cup \mathcal{E}$). -/
theorem outer_upperQuasiorder_of_not_lowerQuasiorder_of_fix {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {F G : U → I} (hF : fuzzyUpperApprox T θ F = F) (hG : fuzzyLowerApprox J θ G = G)
    {E ℰ : Set U} (hE : E ∈ upperClasses T θ F) (hℰ : ℰ ∈ lowerClasses J θ G)
    (hinter : (E ∩ ℰ).Nonempty) {x y z : U} (hx : x ∈ ℰ) (hy : y ∈ E)
    (hnxy : ¬ lowerQuasiorder J θ G x y) (hxz : lowerQuasiorder J θ G x z) :
    upperQuasiorder T θ F y z := by
  rw [upperQuasiorder_eq_lowerQuasiorder_of_conditionC hC θ F]
  rw [lowerQuasiorder_eq_upperQuasiorder_of_conditionC hC θ G] at hnxy hxz
  rw [upperClasses_eq_lowerClasses_of_conditionC hC θ F] at hE
  rw [lowerClasses_eq_upperClasses_of_conditionC hC θ G] at hℰ
  exact outer_lowerQuasiorder_of_not_upperQuasiorder_of_fix hC hθ
    (fuzzyUpperApprox_neg_eq_of_fix hC hG) (fuzzyLowerApprox_neg_eq_of_fix hC hF)
    hℰ hE (Set.inter_comm E ℰ ▸ hinter) hx hy hnxy hxz

/-- Lemma 6.2(ii) (`\label{lem:outer}`, `rough.tex:1249–1251`): for $F = \overline{\theta}_T(f)$,
$G = \underline{\theta}_J(g)$, and intersecting classes $E \in U / E(F)$ and
$\mathcal{E} \in U / \varepsilon(G)$, if $(x, y) \notin \varrho(G)$ for $x \in \mathcal{E}$ and
$y \in E$, then $(x, z) \in \varrho(G)$ implies $(y, z) \in R(F)$ for every $z \in U$ (in
particular for $z \notin E \cup \mathcal{E}$). -/
theorem outer_upperQuasiorder_of_not_lowerQuasiorder {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {f g F G : U → I} (hF : F = fuzzyUpperApprox T θ f) (hG : G = fuzzyLowerApprox J θ g)
    {E ℰ : Set U} (hE : E ∈ upperClasses T θ F) (hℰ : ℰ ∈ lowerClasses J θ G)
    (hinter : (E ∩ ℰ).Nonempty) {x y z : U} (hx : x ∈ ℰ) (hy : y ∈ E)
    (hnxy : ¬ lowerQuasiorder J θ G x y) (hxz : lowerQuasiorder J θ G x z) :
    upperQuasiorder T θ F y z :=
  outer_upperQuasiorder_of_not_lowerQuasiorder_of_fix hC hθ
    (hF ▸ hC.isConditionID.fuzzyUpperApprox_idem (hθ.isTQuasiorder T) f)
    (hG ▸ hC.isConditionID.fuzzyLowerApprox_idem (hθ.isTQuasiorder T) g)
    hE hℰ hinter hx hy hnxy hxz

/-- Fixed-point form of Corollary 6.3(i) (`\label{cor:outer}`, `rough.tex:1280–1283`): if
$E \in U / E(F)$ intersects a maximal $\varepsilon(G)$ class $\mathcal{E}$, then either
$(x, y) \in R(F)$ for all $x \in E$ and $y \in \mathcal{E}$, or $E \subseteq \mathcal{E}$ and no
$t \in E$ and $z \notin \mathcal{E}$ satisfy $(t, z) \in R(F)$. -/
theorem maxLowerClass_forall_upperQuasiorder_or_subset_of_fix {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {F G : U → I} (hF : fuzzyUpperApprox T θ F = F) (hG : fuzzyLowerApprox J θ G = G)
    {E ℰ : Set U} (hE : E ∈ upperClasses T θ F) (hmaxℰ : IsMaxLowerClass J θ G ℰ)
    (hinter : (E ∩ ℰ).Nonempty) :
    (∀ x ∈ E, ∀ y ∈ ℰ, upperQuasiorder T θ F x y) ∨
      (E ⊆ ℰ ∧ ∀ t ∈ E, ∀ z ∉ ℰ, ¬ upperQuasiorder T θ F t z) := by
  by_cases hall : ∀ x ∈ E, ∀ y ∈ ℰ, upperQuasiorder T θ F x y
  · exact Or.inl hall
  · refine Or.inr ?_
    push Not at hall
    rcases hall with ⟨x₀, hx₀, y₀, hy₀, hnxy₀⟩
    have hpF := isPreorder_upperQuasiorder_of_fix T (hθ.isTQuasiorder T) hF
    have hpG := isPreorder_lowerQuasiorder_of_fix hC.isConditionID (hθ.isTQuasiorder T) hG
    have hℰ := (isMaxLowerClass_iff.mp hmaxℰ).1
    have hnotG := (isMaxLowerClass_iff_forall_notMem hpG hℰ).mp hmaxℰ
    refine ⟨fun a ha ↦ ?_, fun t ht z hz htz ↦ ?_⟩
    · by_contra haℰ
      have hay₀ : upperQuasiorder T θ F a y₀ :=
        (upperQuasiorder_or_lowerQuasiorder_of_inter_nonempty_of_fix hC.isConditionID hθ hF hG
          hE hℰ hinter ha hy₀).resolve_right (hnotG y₀ hy₀ a haℰ)
      have ha_mem : a ∈ upperClass T θ F x₀ := (upperClass_eq_of_mem hpF hE hx₀).symm ▸ ha
      exact hnxy₀ (hpF.trans x₀ a y₀ (upperEquiv_iff.mp (mem_upperClass_iff.mp ha_mem)).1 hay₀)
    · have ht_mem : t ∈ upperClass T θ F x₀ := (upperClass_eq_of_mem hpF hE hx₀).symm ▸ ht
      have hx₀z : upperQuasiorder T θ F x₀ z :=
        hpF.trans x₀ t z (upperEquiv_iff.mp (mem_upperClass_iff.mp ht_mem)).1 htz
      exact hnotG y₀ hy₀ z hz
        (outer_lowerQuasiorder_of_not_upperQuasiorder_of_fix hC hθ hF hG hE hℰ hinter hx₀ hy₀
          hnxy₀ hx₀z)

/-- Corollary 6.3(i) (`\label{cor:outer}`, `rough.tex:1280–1283`): for $F = \overline{\theta}_T(f)$
and $G = \underline{\theta}_J(g)$, if $E \in U / E(F)$ intersects a maximal $\varepsilon(G)$ class
$\mathcal{E}$, then either $(x, y) \in R(F)$ for all $x \in E$ and $y \in \mathcal{E}$, or
$E \subseteq \mathcal{E}$ and no $t \in E$ and $z \notin \mathcal{E}$ satisfy $(t, z) \in R(F)$. -/
theorem maxLowerClass_forall_upperQuasiorder_or_subset {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {f g F G : U → I} (hF : F = fuzzyUpperApprox T θ f) (hG : G = fuzzyLowerApprox J θ g)
    {E ℰ : Set U} (hE : E ∈ upperClasses T θ F) (hmaxℰ : IsMaxLowerClass J θ G ℰ)
    (hinter : (E ∩ ℰ).Nonempty) :
    (∀ x ∈ E, ∀ y ∈ ℰ, upperQuasiorder T θ F x y) ∨
      (E ⊆ ℰ ∧ ∀ t ∈ E, ∀ z ∉ ℰ, ¬ upperQuasiorder T θ F t z) :=
  maxLowerClass_forall_upperQuasiorder_or_subset_of_fix hC hθ
    (hF ▸ hC.isConditionID.fuzzyUpperApprox_idem (hθ.isTQuasiorder T) f)
    (hG ▸ hC.isConditionID.fuzzyLowerApprox_idem (hθ.isTQuasiorder T) g)
    hE hmaxℰ hinter

/-- Fixed-point form of Corollary 6.3(ii) (`\label{cor:outer}`, `rough.tex:1285–1287`): if
$\mathcal{E}$ is a maximal $\varepsilon(G)$ class, $E \in U / E(F)$ satisfies $E \subset
\mathcal{E}$ (which automatically ensures $(E \cap \mathcal{E}) \ne \emptyset$), and no $x \in E$
and $y \in \mathcal{E} \setminus E$ satisfy $(x, y) \in R(F)$, then $E$ is a maximal $E(F)$
class. -/
theorem isMaxUpperClass_of_ssubset_maxLowerClass_of_fix {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {F G : U → I} (hF : fuzzyUpperApprox T θ F = F) (hG : fuzzyLowerApprox J θ G = G)
    {E ℰ : Set U} (hE : E ∈ upperClasses T θ F) (hmaxℰ : IsMaxLowerClass J θ G ℰ)
    (hss : E ⊂ ℰ) (hdisj : ∀ x ∈ E, ∀ y ∈ ℰ \ E, ¬ upperQuasiorder T θ F x y) :
    IsMaxUpperClass T θ F E := by
  have hpF := isPreorder_upperQuasiorder_of_fix T (hθ.isTQuasiorder T) hF
  have hpG := isPreorder_lowerQuasiorder_of_fix hC.isConditionID (hθ.isTQuasiorder T) hG
  have hℰ := (isMaxLowerClass_iff.mp hmaxℰ).1
  have hnotG := (isMaxLowerClass_iff_forall_notMem hpG hℰ).mp hmaxℰ
  rcases Set.exists_of_ssubset hss with ⟨y, hyℰ, hyE⟩
  refine (isMaxUpperClass_iff_forall_notMem hpF hE).mpr fun x hx z hz hxz ↦ ?_
  by_cases hzℰ : z ∈ ℰ
  · exact hdisj x hx z ⟨hzℰ, hz⟩ hxz
  · exact hnotG y hyℰ z hzℰ
      (outer_lowerQuasiorder_of_not_upperQuasiorder_of_fix hC hθ hF hG hE hℰ
        ⟨x, hx, hss.subset hx⟩ hx hyℰ (hdisj x hx y ⟨hyℰ, hyE⟩) hxz)

/-- Corollary 6.3(ii) (`\label{cor:outer}`, `rough.tex:1285–1287`): for $F = \overline{\theta}_T(f)$
and $G = \underline{\theta}_J(g)$, if $\mathcal{E}$ is a maximal $\varepsilon(G)$ class,
$E \in U / E(F)$ satisfies $E \subset \mathcal{E}$ (automatically ensuring
$(E \cap \mathcal{E}) \ne \emptyset$), and no $x \in E$ and $y \in \mathcal{E} \setminus E$ satisfy
$(x, y) \in R(F)$, then $E$ is a maximal $E(F)$ class. -/
theorem isMaxUpperClass_of_ssubset_maxLowerClass {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {f g F G : U → I} (hF : F = fuzzyUpperApprox T θ f) (hG : G = fuzzyLowerApprox J θ g)
    {E ℰ : Set U} (hE : E ∈ upperClasses T θ F) (hmaxℰ : IsMaxLowerClass J θ G ℰ)
    (hss : E ⊂ ℰ) (hdisj : ∀ x ∈ E, ∀ y ∈ ℰ \ E, ¬ upperQuasiorder T θ F x y) :
    IsMaxUpperClass T θ F E :=
  isMaxUpperClass_of_ssubset_maxLowerClass_of_fix hC hθ
    (hF ▸ hC.isConditionID.fuzzyUpperApprox_idem (hθ.isTQuasiorder T) f)
    (hG ▸ hC.isConditionID.fuzzyLowerApprox_idem (hθ.isTQuasiorder T) g)
    hE hmaxℰ hss hdisj

/-- Fixed-point form of Corollary 6.3(iii) (`\label{cor:outer}`, `rough.tex:1289–1291`): if a
maximal $E(F)$ class $E$ intersects $\mathcal{E} \in U / \varepsilon(G)$, then either
$(x, y) \in \varrho(G)$ for all $x \in \mathcal{E}$ and $y \in E$, or $\mathcal{E} \subseteq E$ and
no $t \in \mathcal{E}$ and $z \notin E$ satisfy $(t, z) \in \varrho(G)$. -/
theorem maxUpperClass_forall_lowerQuasiorder_or_subset_of_fix {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {F G : U → I} (hF : fuzzyUpperApprox T θ F = F) (hG : fuzzyLowerApprox J θ G = G)
    {E ℰ : Set U} (hmaxE : IsMaxUpperClass T θ F E) (hℰ : ℰ ∈ lowerClasses J θ G)
    (hinter : (E ∩ ℰ).Nonempty) :
    (∀ x ∈ ℰ, ∀ y ∈ E, lowerQuasiorder J θ G x y) ∨
      (ℰ ⊆ E ∧ ∀ t ∈ ℰ, ∀ z ∉ E, ¬ lowerQuasiorder J θ G t z) := by
  simp only [lowerQuasiorder_eq_upperQuasiorder_of_conditionC hC θ G]
  rw [isMaxUpperClass_iff_isMaxLowerClass_of_conditionC hC θ F E] at hmaxE
  rw [lowerClasses_eq_upperClasses_of_conditionC hC θ G] at hℰ
  exact maxLowerClass_forall_upperQuasiorder_or_subset_of_fix hC hθ
    (fuzzyUpperApprox_neg_eq_of_fix hC hG) (fuzzyLowerApprox_neg_eq_of_fix hC hF)
    hℰ hmaxE (Set.inter_comm E ℰ ▸ hinter)

/-- Corollary 6.3(iii) (`\label{cor:outer}`, `rough.tex:1289–1291`): for
$F = \overline{\theta}_T(f)$ and $G = \underline{\theta}_J(g)$, if a maximal $E(F)$ class $E$
intersects $\mathcal{E} \in U / \varepsilon(G)$, then either $(x, y) \in \varrho(G)$ for all
$x \in \mathcal{E}$ and $y \in E$, or $\mathcal{E} \subseteq E$ and no $t \in \mathcal{E}$ and
$z \notin E$ satisfy $(t, z) \in \varrho(G)$. -/
theorem maxUpperClass_forall_lowerQuasiorder_or_subset {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {f g F G : U → I} (hF : F = fuzzyUpperApprox T θ f) (hG : G = fuzzyLowerApprox J θ g)
    {E ℰ : Set U} (hmaxE : IsMaxUpperClass T θ F E) (hℰ : ℰ ∈ lowerClasses J θ G)
    (hinter : (E ∩ ℰ).Nonempty) :
    (∀ x ∈ ℰ, ∀ y ∈ E, lowerQuasiorder J θ G x y) ∨
      (ℰ ⊆ E ∧ ∀ t ∈ ℰ, ∀ z ∉ E, ¬ lowerQuasiorder J θ G t z) :=
  maxUpperClass_forall_lowerQuasiorder_or_subset_of_fix hC hθ
    (hF ▸ hC.isConditionID.fuzzyUpperApprox_idem (hθ.isTQuasiorder T) f)
    (hG ▸ hC.isConditionID.fuzzyLowerApprox_idem (hθ.isTQuasiorder T) g)
    hmaxE hℰ hinter

/-- Fixed-point form of Corollary 6.3(iv) (`\label{cor:outer}`, `rough.tex:1293–1295`): if $E$ is a
maximal $E(F)$ class, $\mathcal{E} \in U / \varepsilon(G)$ satisfies $\mathcal{E} \subset E$
(automatically ensuring $(E \cap \mathcal{E}) \ne \emptyset$), and no $x \in \mathcal{E}$ and
$y \in E \setminus \mathcal{E}$ satisfy $(x, y) \in \varrho(G)$, then $\mathcal{E}$ is a maximal
$\varepsilon(G)$ class. -/
theorem isMaxLowerClass_of_ssubset_maxUpperClass_of_fix {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {F G : U → I} (hF : fuzzyUpperApprox T θ F = F) (hG : fuzzyLowerApprox J θ G = G)
    {E ℰ : Set U} (hmaxE : IsMaxUpperClass T θ F E) (hℰ : ℰ ∈ lowerClasses J θ G)
    (hss : ℰ ⊂ E) (hdisj : ∀ x ∈ ℰ, ∀ y ∈ E \ ℰ, ¬ lowerQuasiorder J θ G x y) :
    IsMaxLowerClass J θ G ℰ := by
  rw [isMaxLowerClass_iff_isMaxUpperClass_neg hC.isConditionID
    hC.isConditionD.involutive_naturalNegation θ G ℰ, hC.naturalNegation_eq]
  rw [isMaxUpperClass_iff_isMaxLowerClass_of_conditionC hC θ F E] at hmaxE
  rw [lowerClasses_eq_upperClasses_of_conditionC hC θ G] at hℰ
  simp only [lowerQuasiorder_eq_upperQuasiorder_of_conditionC hC θ G] at hdisj
  exact isMaxUpperClass_of_ssubset_maxLowerClass_of_fix hC hθ
    (fuzzyUpperApprox_neg_eq_of_fix hC hG) (fuzzyLowerApprox_neg_eq_of_fix hC hF)
    hℰ hmaxE hss hdisj

/-- Corollary 6.3(iv) (`\label{cor:outer}`, `rough.tex:1293–1295`): for
$F = \overline{\theta}_T(f)$ and $G = \underline{\theta}_J(g)$, if $E$ is a maximal $E(F)$ class,
$\mathcal{E} \in U / \varepsilon(G)$ satisfies $\mathcal{E} \subset E$ (automatically ensuring
$(E \cap \mathcal{E}) \ne \emptyset$), and no $x \in \mathcal{E}$ and
$y \in E \setminus \mathcal{E}$ satisfy $(x, y) \in \varrho(G)$, then $\mathcal{E}$ is a maximal
$\varepsilon(G)$ class. -/
theorem isMaxLowerClass_of_ssubset_maxUpperClass {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {f g F G : U → I} (hF : F = fuzzyUpperApprox T θ f) (hG : G = fuzzyLowerApprox J θ g)
    {E ℰ : Set U} (hmaxE : IsMaxUpperClass T θ F E) (hℰ : ℰ ∈ lowerClasses J θ G)
    (hss : ℰ ⊂ E) (hdisj : ∀ x ∈ ℰ, ∀ y ∈ E \ ℰ, ¬ lowerQuasiorder J θ G x y) :
    IsMaxLowerClass J θ G ℰ :=
  isMaxLowerClass_of_ssubset_maxUpperClass_of_fix hC hθ
    (hF ▸ hC.isConditionID.fuzzyUpperApprox_idem (hθ.isTQuasiorder T) f)
    (hG ▸ hC.isConditionID.fuzzyLowerApprox_idem (hθ.isTQuasiorder T) g)
    hmaxE hℰ hss hdisj

end Lemma62AndCorollary63

section Proposition64

variable {U : Type*}

/-- Fixed-point form of Proposition 6.4(i) (`\label{prop:lowerupper}`, `rough.tex:1328–1330`):
over a finite-range similarity relation $\theta$ under Condition `(C)`, if
$\overline{\theta}_T(F) = F$ and $\{a\}$ is a maximal $E(F)$ class, then every $h : U \to [0, 1]$
satisfying $F(a) \le \overline{\theta}_T(h)(a)$ satisfies $\overline{\theta}_T(h)(a) = h(a)$. -/
theorem fuzzyUpperApprox_apply_eq_of_isMaxUpperClass_singleton_of_fix {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {F h : U → I}
    (hF : fuzzyUpperApprox T θ F = F) {a : U} (hmax : IsMaxUpperClass T θ F {a})
    (hle : F a ≤ fuzzyUpperApprox T θ h a) :
    fuzzyUpperApprox T θ h a = h a := by
  have hrefl : IsFuzzyReflexive θ := (isTSimilarity_iff.mp (hθ.isTSimilarity T)).1
  refine le_antisymm ?_ (self_le_fuzzyUpperApprox T hrefl h a)
  by_cases hex : ∃ y₀ : U, y₀ ≠ a
  · have hpF := isPreorder_upperQuasiorder_of_fix T (hθ.isTQuasiorder T) hF
    have hnotF :=
      (isMaxUpperClass_iff_forall_notMem hpF (isMaxUpperClass_iff.mp hmax).1).mp hmax
    set S : Set I := (θ a) '' ({a}ᶜ : Set U)
    have hSfin : S.Finite := hθfin.subset fun v hv ↦ by
      rcases hv with ⟨y, _, rfl⟩
      exact ⟨(a, y), rfl⟩
    rcases hex with ⟨y₀, hy₀⟩
    have hSne : S.Nonempty := ⟨θ a y₀, y₀, Set.mem_compl_singleton_iff.mpr hy₀, rfl⟩
    set m : I := hSfin.toFinset.max' (hSfin.toFinset_nonempty.mpr hSne)
    have hm_mem : m ∈ S := hSfin.mem_toFinset.mp (Finset.max'_mem _ _)
    rcases hm_mem with ⟨ys, hys, hm_eq⟩
    have hys_ne : ys ≠ a := Set.mem_compl_singleton_iff.mp hys
    have hm_lt_Fa : m < F a := hm_eq ▸ (not_upperQuasiorder_iff_lt_of_conditionC hC hθ hF).mp
      (hnotF a (Set.mem_singleton a) ys (Set.notMem_singleton_iff.mpr hys_ne))
    have hm_lt : m < fuzzyUpperApprox T θ h a := hm_lt_Fa.trans_le hle
    have h_le_max : fuzzyUpperApprox T θ h a ≤ max (h a) m := by
      rw [fuzzyUpperApprox_apply]
      refine iSup_le fun y ↦ ?_
      by_cases hya : y = a
      · subst hya
        exact (T.le_right (θ y y) (h y)).trans (le_max_left _ _)
      · have hy_mem : θ a y ∈ S := ⟨y, Set.mem_compl_singleton_iff.mpr hya, rfl⟩
        exact (T.le_left (θ a y) (h y)).trans
          ((Finset.le_max' _ (θ a y) (hSfin.mem_toFinset.mpr hy_mem)).trans (le_max_right _ _))
    rcases le_max_iff.mp h_le_max with h_le_ha | h_le_m
    · exact h_le_ha
    · exact absurd h_le_m hm_lt.not_ge
  · rw [fuzzyUpperApprox_apply]
    refine iSup_le fun y ↦ ?_
    have hya : y = a := Classical.not_not.mp (not_exists.mp hex y)
    subst hya
    exact T.le_right (θ y y) (h y)

/-- Proposition 6.4(i) (`\label{prop:lowerupper}`, `rough.tex:1328–1330`): over a finite-range
similarity relation $\theta$ under Condition `(C)`, if $F = \overline{\theta}_T(f)$ and $\{a\}$ is
a maximal $E(F)$ class, then every $h : U \to [0, 1]$ satisfying
$F(a) \le \overline{\theta}_T(h)(a)$ satisfies $\overline{\theta}_T(h)(a) = h(a)$. -/
theorem fuzzyUpperApprox_apply_eq_of_isMaxUpperClass_singleton {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {f F h : U → I}
    (hF : F = fuzzyUpperApprox T θ f) {a : U} (hmax : IsMaxUpperClass T θ F {a})
    (hle : F a ≤ fuzzyUpperApprox T θ h a) :
    fuzzyUpperApprox T θ h a = h a :=
  fuzzyUpperApprox_apply_eq_of_isMaxUpperClass_singleton_of_fix hC hθ hθfin
    (hF ▸ hC.isConditionID.fuzzyUpperApprox_idem (hθ.isTQuasiorder T) f) hmax hle

/-- Fixed-point form of Proposition 6.4(ii) (`\label{prop:lowerupper}`, `rough.tex:1332–1334`):
over a finite-range similarity relation $\theta$ under Condition `(C)`, if
$\underline{\theta}_J(G) = G$ and $\{b\}$ is a maximal $\varepsilon(G)$ class, then every
$h : U \to [0, 1]$ satisfying $\underline{\theta}_J(h)(b) \le G(b)$ satisfies
$\underline{\theta}_J(h)(b) = h(b)$. -/
theorem fuzzyLowerApprox_apply_eq_of_isMaxLowerClass_singleton_of_fix {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {G h : U → I}
    (hG : fuzzyLowerApprox J θ G = G) {b : U} (hmax : IsMaxLowerClass J θ G {b})
    (hle : fuzzyLowerApprox J θ h b ≤ G b) :
    fuzzyLowerApprox J θ h b = h b := by
  have hrefl : IsFuzzyReflexive θ := (isTSimilarity_iff.mp (hθ.isTSimilarity T)).1
  have hJ_eq : J = anImplication SNorm.godel N := (isConditionC_iff.mp hC).2.2
  refine le_antisymm (fuzzyLowerApprox_le_self hC.isConditionID.hasLeftNeutrality hrefl h b) ?_
  by_cases hex : ∃ y₀ : U, y₀ ≠ b
  · have hpG := isPreorder_lowerQuasiorder_of_fix hC.isConditionID (hθ.isTQuasiorder T) hG
    have hnotG :=
      (isMaxLowerClass_iff_forall_notMem hpG (isMaxLowerClass_iff.mp hmax).1).mp hmax
    set S : Set I := (fun y ↦ N (θ b y)) '' ({b}ᶜ : Set U)
    have hSfin : S.Finite := (hθfin.image N).subset fun v hv ↦ by
      rcases hv with ⟨y, _, rfl⟩
      exact ⟨θ b y, ⟨(b, y), rfl⟩, rfl⟩
    rcases hex with ⟨y₀, hy₀⟩
    have hSne : S.Nonempty := ⟨N (θ b y₀), y₀, Set.mem_compl_singleton_iff.mpr hy₀, rfl⟩
    set m : I := hSfin.toFinset.min' (hSfin.toFinset_nonempty.mpr hSne)
    have hm_mem : m ∈ S := hSfin.mem_toFinset.mp (Finset.min'_mem _ _)
    rcases hm_mem with ⟨ys, hys, hm_eq⟩
    have hys_ne : ys ≠ b := Set.mem_compl_singleton_iff.mp hys
    have hGb_lt_m : G b < m := hm_eq ▸ (not_lowerQuasiorder_iff_lt_neg_of_conditionC hC hθ hG).mp
      (hnotG b (Set.mem_singleton b) ys (Set.notMem_singleton_iff.mpr hys_ne))
    have hlt_m : fuzzyLowerApprox J θ h b < m := hle.trans_lt hGb_lt_m
    have h_min_le : min (h b) m ≤ fuzzyLowerApprox J θ h b := by
      rw [fuzzyLowerApprox_apply]
      refine le_iInf fun y ↦ ?_
      rw [hJ_eq, anImplication_apply, SNorm.godel_apply]
      by_cases hyb : y = b
      · subst hyb
        exact (min_le_left _ _).trans (le_max_right _ _)
      · have hy_mem : N (θ b y) ∈ S := ⟨y, Set.mem_compl_singleton_iff.mpr hyb, rfl⟩
        exact (min_le_right _ _).trans
          ((Finset.min'_le _ (N (θ b y)) (hSfin.mem_toFinset.mpr hy_mem)).trans
            (le_max_left _ _))
    rcases min_le_iff.mp h_min_le with h_hb_le | h_m_le
    · exact h_hb_le
    · exact absurd h_m_le hlt_m.not_ge
  · rw [fuzzyLowerApprox_apply]
    refine le_iInf fun y ↦ ?_
    have hyb : y = b := Classical.not_not.mp (not_exists.mp hex y)
    subst hyb
    rw [hJ_eq, anImplication_apply, SNorm.godel_apply]
    exact le_max_right _ _

/-- Proposition 6.4(ii) (`\label{prop:lowerupper}`, `rough.tex:1332–1334`): over a finite-range
similarity relation $\theta$ under Condition `(C)`, if $G = \underline{\theta}_J(g)$ and $\{b\}$ is
a maximal $\varepsilon(G)$ class, then every $h : U \to [0, 1]$ satisfying
$\underline{\theta}_J(h)(b) \le G(b)$ satisfies $\underline{\theta}_J(h)(b) = h(b)$. -/
theorem fuzzyLowerApprox_apply_eq_of_isMaxLowerClass_singleton {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {g G h : U → I}
    (hG : G = fuzzyLowerApprox J θ g) {b : U} (hmax : IsMaxLowerClass J θ G {b})
    (hle : fuzzyLowerApprox J θ h b ≤ G b) :
    fuzzyLowerApprox J θ h b = h b :=
  fuzzyLowerApprox_apply_eq_of_isMaxLowerClass_singleton_of_fix hC hθ hθfin
    (hG ▸ hC.isConditionID.fuzzyLowerApprox_idem (hθ.isTQuasiorder T) g) hmax hle

end Proposition64

end Papers.arxiv_2309_04280
