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

public import Papers.arxiv_2309_04280.Defs
import Mathlib.Data.Finset.Max

/-!
# Equivalence Classes Induced by $R(F)$ and $\varrho(G)$ (`arXiv:2309.04280v1`, §4)

This module formalizes Section 4 of Gégény and Radeleczki
(`arXiv:2309.04280v1`), establishing the structural properties of the equivalence classes and
maximal equivalence classes of the induced quasiorders $R(F)$ and $\varrho(G)$:

1. **Class nonemptiness and partition disjointness**: every $E(F)$ or $\varepsilon(G)$ class is
   nonempty, and overlapping classes coincide.
2. **Lemma 4.1**: constancy of $F$ and $G$ on equivalence classes,
   strict inequalities against elements outside a maximal class, and duality between $E(F)$ and
   $\varepsilon(n(F))$ when the natural negation $n(x) = x \vartriangleright 0$ is involutive.
3. **Corollary 4.2**: comparability ($E \subseteq \mathcal{E}$ or
   $\mathcal{E} \subseteq E$) of intersecting maximal classes, and quasiorder dichotomy over a
   similarity relation.
4. **Proposition 4.3 and Corollary 4.4**: strict monotonicity of $F$ (and strict antitonicity of
$G$)
   along distinct comparable classes, implying existence of a maximal class above every class in
   the finite-range setting.
5. **Proposition 4.5**: recovery of $F = \overline{\theta}_T(h)$ and
   $G = \underline{\theta}_J(h)$ from agreement at one representative per maximal class.
6. **Proposition 4.6, Corollary 4.7, and
   Corollary 4.8**: maximum/minimum representations on maximal classes,
   exactness on singleton maximal classes, and coincidence of $F$ and $G$ when all singletons in a
   maximal class are maximal for the dual operator.

Both fixed-point formulations (`_of_fix`, assuming $\overline{\theta}_T(F) = F$ or
$\underline{\theta}_J(G) = G$, used directly in Sections 5 and 7 before a single reference fuzzy
set is constructed) and paper-binder formulations ($F = \overline{\theta}_T(f)$,
$G = \underline{\theta}_J(g)$) are provided for Lemma 4.1 through Proposition 4.5.

## Main declarations

- `Papers.arxiv_2309_04280.upperClass_nonempty_of_mem`,
  `Papers.arxiv_2309_04280.lowerClass_nonempty_of_mem`,
  `Papers.arxiv_2309_04280.upperClasses_eq_of_inter_nonempty`,
  `Papers.arxiv_2309_04280.lowerClasses_eq_of_inter_nonempty`.
- `Papers.arxiv_2309_04280.upperClass_eq_and_le_rel`,
  `Papers.arxiv_2309_04280.lowerClass_eq_and_neg_rel_le`,
  `Papers.arxiv_2309_04280.maxUpperClass_lt_and_rel_lt`,
  `Papers.arxiv_2309_04280.maxLowerClass_lt_and_rel_lt`,
  `Papers.arxiv_2309_04280.upperClasses_eq_lowerClasses_neg`,
  `Papers.arxiv_2309_04280.isMaxUpperClass_iff_isMaxLowerClass_neg`.
- `Papers.arxiv_2309_04280.maxUpperClass_subset_or_subset_maxLowerClass`,
  `Papers.arxiv_2309_04280.upperQuasiorder_or_lowerQuasiorder_of_inter_nonempty`.
- `Papers.arxiv_2309_04280.lt_of_upperFactorLE_of_ne`,
  `Papers.arxiv_2309_04280.gt_of_lowerFactorLE_of_ne`.
- `Papers.arxiv_2309_04280.exists_maxUpperClass_ge`,
  `Papers.arxiv_2309_04280.exists_maxLowerClass_ge`.
- `Papers.arxiv_2309_04280.fuzzyUpperApprox_eq_of_forall_maxUpperClass`,
  `Papers.arxiv_2309_04280.fuzzyLowerApprox_eq_of_forall_maxLowerClass`.
- `Papers.arxiv_2309_04280.isGreatest_image_of_isMaxUpperClass`,
  `Papers.arxiv_2309_04280.eq_sSup_image_of_isMaxUpperClass`,
  `Papers.arxiv_2309_04280.isLeast_image_of_isMaxLowerClass`,
  `Papers.arxiv_2309_04280.eq_sInf_image_of_isMaxLowerClass`.
- `Papers.arxiv_2309_04280.apply_eq_of_isMaxUpperClass_singleton`,
  `Papers.arxiv_2309_04280.apply_eq_of_isMaxLowerClass_singleton`.
- `Papers.arxiv_2309_04280.exists_eq_of_isMaxUpperClass_forall_singleton_maxLower`,
  `Papers.arxiv_2309_04280.exists_eq_of_isMaxLowerClass_forall_singleton_maxUpper`.

## Source correspondence

- `rough.tex` (`arXiv:2309.04280v1`):
  - Lines 585–651: Lemma 4.1(i)–(v).
  - Lines 653–683: Corollary 4.2(i)–(ii).
  - Lines 685–712: Proposition 4.3(i)–(ii).
  - Lines 719–741: Corollary 4.4.
  - Lines 745–769: Proposition 4.5(i)–(ii).
  - Lines 771–839: Proposition 4.6(i)–(ii).
  - Lines 843–853: Corollary 4.7(i)–(ii).
  - Lines 855–872: Corollary 4.8(i)–(ii).
-/

public section

namespace Papers.arxiv_2309_04280

open FuzzyRoughSet
open scoped unitInterval

section PartitionHelpers

variable {U : Type*}

/-- Every $E(F)$-equivalence class is nonempty when $R(F)$ is a quasiorder. -/
theorem upperClass_nonempty_of_mem {T : I → I → I} {θ : U → U → I} {F : U → I}
    (hp : IsPreorder U (upperQuasiorder T θ F)) {E : Set U}
    (hE : E ∈ upperClasses T θ F) : E.Nonempty := by
  rcases mem_upperClasses_iff.mp hE with ⟨a, rfl⟩
  exact ⟨a, mem_upperClass_self ⟨hp.refl⟩ a⟩

/-- Every $\varepsilon(G)$-equivalence class is nonempty when $\varrho(G)$ is a quasiorder. -/
theorem lowerClass_nonempty_of_mem {J : I → I → I} {θ : U → U → I} {G : U → I}
    (hp : IsPreorder U (lowerQuasiorder J θ G)) {ℰ : Set U}
    (hℰ : ℰ ∈ lowerClasses J θ G) : ℰ.Nonempty := by
  rcases mem_lowerClasses_iff.mp hℰ with ⟨a, rfl⟩
  exact ⟨a, mem_lowerClass_self ⟨hp.refl⟩ a⟩

/-- Intersecting $E(F)$-equivalence classes coincide when $R(F)$ is a quasiorder. -/
theorem upperClasses_eq_of_inter_nonempty {T : I → I → I} {θ : U → U → I} {F : U → I}
    (hp : IsPreorder U (upperQuasiorder T θ F)) {E₁ E₂ : Set U}
    (hE₁ : E₁ ∈ upperClasses T θ F) (hE₂ : E₂ ∈ upperClasses T θ F)
    (h : (E₁ ∩ E₂).Nonempty) : E₁ = E₂ := by
  rcases h with ⟨a, ha₁, ha₂⟩
  exact (upperClass_eq_of_mem hp hE₁ ha₁).symm.trans (upperClass_eq_of_mem hp hE₂ ha₂)

/-- Intersecting $\varepsilon(G)$-equivalence classes coincide when $\varrho(G)$ is a
quasiorder. -/
theorem lowerClasses_eq_of_inter_nonempty {J : I → I → I} {θ : U → U → I} {G : U → I}
    (hp : IsPreorder U (lowerQuasiorder J θ G)) {ℰ₁ ℰ₂ : Set U}
    (hℰ₁ : ℰ₁ ∈ lowerClasses J θ G) (hℰ₂ : ℰ₂ ∈ lowerClasses J θ G)
    (h : (ℰ₁ ∩ ℰ₂).Nonempty) : ℰ₁ = ℰ₂ := by
  rcases h with ⟨a, ha₁, ha₂⟩
  exact (lowerClass_eq_of_mem hp hℰ₁ ha₁).symm.trans (lowerClass_eq_of_mem hp hℰ₂ ha₂)

end PartitionHelpers

section Lemma41

variable {U : Type*}

/-- Fixed-point form of Lemma 4.1(i) (`\label{lem:assertions}`, `rough.tex:589–590`): on any
$E(F)$ class $E$ of a fixed point $\overline{\theta}_T(F) = F$, $F(a) = F(b) \le \theta(a, b)$
for all $a, b \in E$. -/
theorem upperClass_eq_and_le_rel_of_fix (T : TNorm) {θ : U → U → I} (hθ : IsTSimilarity T θ)
    {F : U → I} (hF : fuzzyUpperApprox T θ F = F) {E : Set U} (hE : E ∈ upperClasses T θ F)
    {a b : U} (ha : a ∈ E) (hb : b ∈ E) : F a = F b ∧ F a ≤ θ a b := by
  have hp := isPreorder_upperQuasiorder_of_fix T hθ.isTQuasiorder hF
  have hb' : b ∈ upperClass T θ F a := (upperClass_eq_of_mem hp hE ha).symm ▸ hb
  rcases upperEquiv_iff.mp (mem_upperClass_iff.mp hb') with ⟨hab, hba⟩
  have h1 : F a ≤ F b := (upperQuasiorder_iff.mp hab).trans_le (T.le_right _ _)
  have h2 : F b ≤ F a := (upperQuasiorder_iff.mp hba).trans_le (T.le_right _ _)
  exact ⟨le_antisymm h1 h2, upperQuasiorder_le_rel T hab⟩

/-- Lemma 4.1(i) (`\label{lem:assertions}`, `rough.tex:589–590`): for $F = \overline{\theta}_T(f)$
and any $E(F)$ class $E$, $F(a) = F(b) \le \theta(a, b)$ holds for all $a, b \in E$. -/
theorem upperClass_eq_and_le_rel {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) {f F : U → I} (hF : F = fuzzyUpperApprox T θ f)
    {E : Set U} (hE : E ∈ upperClasses T θ F) {a b : U} (ha : a ∈ E) (hb : b ∈ E) :
    F a = F b ∧ F a ≤ θ a b :=
  upperClass_eq_and_le_rel_of_fix T hθ (hF ▸ hID.fuzzyUpperApprox_idem hθ.isTQuasiorder f) hE ha hb

/-- Fixed-point form of Lemma 4.1(ii) (`\label{lem:assertions}`, `rough.tex:592–593`): on any
$\varepsilon(G)$ class $\mathcal{E}$ of a fixed point $\underline{\theta}_J(G) = G$,
$G(a) = G(b)$ and $n(\theta(a, b)) \le G(a)$ for all $a, b \in \mathcal{E}$. -/
theorem lowerClass_eq_and_neg_rel_le_of_fix {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) {G : U → I} (hG : fuzzyLowerApprox J θ G = G)
    {ℰ : Set U} (hℰ : ℰ ∈ lowerClasses J θ G) {a b : U} (ha : a ∈ ℰ) (hb : b ∈ ℰ) :
    G a = G b ∧ naturalNegation J (θ a b) ≤ G a := by
  have hp := isPreorder_lowerQuasiorder_of_fix hID hθ.isTQuasiorder hG
  have hJ := hID.isFuzzyImplication
  have hb' := hasLeftNeutrality_iff.mp hID.hasLeftNeutrality
  have hmem : b ∈ lowerClass J θ G a := (lowerClass_eq_of_mem hp hℰ ha).symm ▸ hb
  rcases lowerEquiv_iff.mp (mem_lowerClass_iff.mp hmem) with ⟨hab, hba⟩
  have h1 : G b ≤ G a := by
    calc
      G b = J 1 (G b) := (hb' (G b)).symm
      _ ≤ J (θ a b) (G b) := hJ.anti_left (G b) (unitInterval.le_one (θ a b))
      _ = G a := (lowerQuasiorder_iff.mp hab).symm
  have h2 : G a ≤ G b := by
    calc
      G a = J 1 (G a) := (hb' (G a)).symm
      _ ≤ J (θ b a) (G a) := hJ.anti_left (G a) (unitInterval.le_one (θ b a))
      _ = G b := (lowerQuasiorder_iff.mp hba).symm
  exact ⟨le_antisymm h2 h1, neg_rel_le_of_lowerQuasiorder hJ hab⟩

/-- Lemma 4.1(ii) (`\label{lem:assertions}`, `rough.tex:592–593`): for
$G = \underline{\theta}_J(g)$ and any $\varepsilon(G)$ class $\mathcal{E}$, $G(a) = G(b)$ and
$n(\theta(a, b)) \le G(a)$ hold for all $a, b \in \mathcal{E}$. -/
theorem lowerClass_eq_and_neg_rel_le {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) {g G : U → I} (hG : G = fuzzyLowerApprox J θ g)
    {ℰ : Set U} (hℰ : ℰ ∈ lowerClasses J θ G) {a b : U} (ha : a ∈ ℰ) (hb : b ∈ ℰ) :
    G a = G b ∧ naturalNegation J (θ a b) ≤ G a :=
  lowerClass_eq_and_neg_rel_le_of_fix hID hθ
    (hG ▸ hID.fuzzyLowerApprox_idem hθ.isTQuasiorder g) hℰ ha hb

/-- Fixed-point form of Lemma 4.1(iii) (`\label{lem:assertions}`, `rough.tex:595–597`): if $E$ is
a maximal $E(F)$ class of $\overline{\theta}_T(F) = F$, then for all $a, b \in E$ and $z \notin E$,
$\theta(a, z) \odot F(z) < F(a) = F(b) \le \theta(a, b)$ and $\theta(a, z) < \theta(a, b)$. -/
theorem maxUpperClass_lt_and_rel_lt_of_fix (T : TNorm) {θ : U → U → I} (hθ : IsTSimilarity T θ)
    {F : U → I} (hF : fuzzyUpperApprox T θ F = F) {E : Set U} (hmax : IsMaxUpperClass T θ F E)
    {a b z : U} (ha : a ∈ E) (hb : b ∈ E) (hz : z ∉ E) :
    T (θ a z) (F z) < F a ∧ F a = F b ∧ F b ≤ θ a b ∧ θ a z < θ a b := by
  have hp := isPreorder_upperQuasiorder_of_fix T hθ.isTQuasiorder hF
  have hE := (isMaxUpperClass_iff.mp hmax).1
  rcases upperClass_eq_and_le_rel_of_fix T hθ hF hE ha hb with ⟨hab_eq, hab_le⟩
  have hnot := (isMaxUpperClass_iff_forall_notMem hp hE).mp hmax a ha z hz
  have hne : T (θ a z) (F z) ≠ F a := fun heq ↦ hnot (upperQuasiorder_iff.mpr heq.symm)
  have hlt : T (θ a z) (F z) < F a :=
    lt_of_le_of_ne (mul_le_of_fuzzyUpperApprox_eq hF a z) hne
  refine ⟨hlt, hab_eq, hab_eq.symm.trans_le hab_le, ?_⟩
  by_contra hge_rel
  have hle : θ a b ≤ θ a z := not_lt.mp hge_rel
  have hb' : b ∈ upperClass T θ F a := (upperClass_eq_of_mem hp hE ha).symm ▸ hb
  have hab_q : F a = T (θ a b) (F b) :=
    upperQuasiorder_iff.mp (upperEquiv_iff.mp (mem_upperClass_iff.mp hb')).1
  have hsymm := isFuzzySymmetric_iff.mp (isTSimilarity_iff.mp hθ).2.1 z a
  have hFaz : F a ≤ F z := calc
    F a = T (θ a b) (F b) := hab_q
    _ ≤ T (θ a z) (F a) := T.mono hle hab_eq.ge
    _ = T (θ z a) (F a) := by rw [hsymm]
    _ ≤ F z := mul_le_of_fuzzyUpperApprox_eq hF z a
  have hge : F a ≤ T (θ a z) (F z) := calc
    F a = T (θ a b) (F b) := hab_q
    _ ≤ T (θ a z) (F z) := T.mono hle (hab_eq.symm.trans_le hFaz)
  exact hlt.not_ge hge

/-- Lemma 4.1(iii) (`\label{lem:assertions}`, `rough.tex:595–597`): for $F = \overline{\theta}_T(f)$
and a maximal $E(F)$ class $E$, $\theta(a, z) \odot F(z) < F(a) = F(b) \le \theta(a, b)$ and
$\theta(a, z) < \theta(a, b)$ hold for all $a, b \in E$ and $z \notin E$. -/
theorem maxUpperClass_lt_and_rel_lt {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) {f F : U → I} (hF : F = fuzzyUpperApprox T θ f)
    {E : Set U} (hmax : IsMaxUpperClass T θ F E) {a b z : U} (ha : a ∈ E) (hb : b ∈ E)
    (hz : z ∉ E) :
    T (θ a z) (F z) < F a ∧ F a = F b ∧ F b ≤ θ a b ∧ θ a z < θ a b :=
  maxUpperClass_lt_and_rel_lt_of_fix T hθ
    (hF ▸ hID.fuzzyUpperApprox_idem hθ.isTQuasiorder f) hmax ha hb hz

/-- Fixed-point form of Lemma 4.1(iv) (`\label{lem:assertions}`, `rough.tex:599–601`): if
$\mathcal{E}$ is a maximal $\varepsilon(G)$ class of $\underline{\theta}_J(G) = G$, then for all
$a, b \in \mathcal{E}$ and $z \notin \mathcal{E}$,
$n(\theta(a, b)) \le G(a) = G(b) < \theta(a, z) \vartriangleright G(z)$ and
$\theta(a, z) < \theta(a, b)$. -/
theorem maxLowerClass_lt_and_rel_lt_of_fix {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) {G : U → I} (hG : fuzzyLowerApprox J θ G = G)
    {ℰ : Set U} (hmax : IsMaxLowerClass J θ G ℰ) {a b z : U} (ha : a ∈ ℰ) (hb : b ∈ ℰ)
    (hz : z ∉ ℰ) :
    naturalNegation J (θ a b) ≤ G a ∧ G a = G b ∧ G b < J (θ a z) (G z) ∧ θ a z < θ a b := by
  have hp := isPreorder_lowerQuasiorder_of_fix hID hθ.isTQuasiorder hG
  have hJ := hID.isFuzzyImplication
  have hℰ := (isMaxLowerClass_iff.mp hmax).1
  rcases lowerClass_eq_and_neg_rel_le_of_fix hID hθ hG hℰ ha hb with ⟨hab_eq, hneg_le⟩
  have hnot := (isMaxLowerClass_iff_forall_notMem hp hℰ).mp hmax a ha z hz
  have hne : G a ≠ J (θ a z) (G z) := fun heq ↦ hnot (lowerQuasiorder_iff.mpr heq)
  have hlt_a : G a < J (θ a z) (G z) :=
    lt_of_le_of_ne (le_imp_of_fuzzyLowerApprox_eq hG a z) hne
  refine ⟨hneg_le, hab_eq, hab_eq ▸ hlt_a, ?_⟩
  by_contra hge_rel
  have hle : θ a b ≤ θ a z := not_lt.mp hge_rel
  have hb' : b ∈ lowerClass J θ G a := (lowerClass_eq_of_mem hp hℰ ha).symm ▸ hb
  have hab_q : G a = J (θ a b) (G b) :=
    lowerQuasiorder_iff.mp (lowerEquiv_iff.mp (mem_lowerClass_iff.mp hb')).1
  have hsymm := isFuzzySymmetric_iff.mp (isTSimilarity_iff.mp hθ).2.1 z a
  have hGza : G z ≤ G a := calc
    G z ≤ J (θ z a) (G a) := le_imp_of_fuzzyLowerApprox_eq hG z a
    _ = J (θ a z) (G a) := by rw [hsymm]
    _ ≤ J (θ a b) (G b) := (hJ.anti_left (G a) hle).trans (hJ.mono_right (θ a b) hab_eq.le)
    _ = G a := hab_q.symm
  have hle' : J (θ a z) (G z) ≤ G a := calc
    J (θ a z) (G z) ≤ J (θ a b) (G z) := hJ.anti_left (G z) hle
    _ ≤ J (θ a b) (G b) := hJ.mono_right (θ a b) (hGza.trans hab_eq.le)
    _ = G a := hab_q.symm
  exact hlt_a.not_ge hle'

/-- Lemma 4.1(iv) (`\label{lem:assertions}`, `rough.tex:599–601`): for
$G = \underline{\theta}_J(g)$ and a maximal $\varepsilon(G)$ class $\mathcal{E}$,
$n(\theta(a, b)) \le G(a) = G(b) < \theta(a, z) \vartriangleright G(z)$ and
$\theta(a, z) < \theta(a, b)$ hold for all $a, b \in \mathcal{E}$ and $z \notin \mathcal{E}$. -/
theorem maxLowerClass_lt_and_rel_lt {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) {g G : U → I} (hG : G = fuzzyLowerApprox J θ g)
    {ℰ : Set U} (hmax : IsMaxLowerClass J θ G ℰ) {a b z : U} (ha : a ∈ ℰ) (hb : b ∈ ℰ)
    (hz : z ∉ ℰ) :
    naturalNegation J (θ a b) ≤ G a ∧ G a = G b ∧ G b < J (θ a z) (G z) ∧ θ a z < θ a b :=
  maxLowerClass_lt_and_rel_lt_of_fix hID hθ
    (hG ▸ hID.fuzzyLowerApprox_idem hθ.isTQuasiorder g) hmax ha hb hz

/-- Lemma 4.1(v), equivalence-relation identity (`\label{lem:assertions}`, `rough.tex:603–605`):
under Condition `(ID)` with involutive $n(x) = J(x, 0)$, $E(F) = \varepsilon(n(F))$. -/
theorem upperEquiv_eq_lowerEquiv_neg {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    (hinv : Function.Involutive (naturalNegation J)) (θ : U → U → I) (F : U → I) :
    upperEquiv T θ F = lowerEquiv J θ (fun x ↦ naturalNegation J (F x)) := by
  funext a b
  simp only [upperEquiv_iff, lowerEquiv_iff, upperQuasiorder_eq_lowerQuasiorder_neg hID hinv θ F]

/-- Lemma 4.1(v), generator-class identity (`\label{lem:assertions}`, `rough.tex:603–605`):
$[a]_{E(F)} = [a]_{\varepsilon(n(F))}$ when $n(x) = J(x, 0)$ is involutive. -/
theorem upperClass_eq_lowerClass_neg {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    (hinv : Function.Involutive (naturalNegation J)) (θ : U → U → I) (F : U → I) (a : U) :
    upperClass T θ F a = lowerClass J θ (fun x ↦ naturalNegation J (F x)) a := by
  ext x
  simp only [mem_upperClass_iff, mem_lowerClass_iff, upperEquiv_eq_lowerEquiv_neg hID hinv θ F]

/-- Lemma 4.1(v), factor-set identity (`\label{lem:assertions}`, `rough.tex:603–605`):
$U / E(F) = U / \varepsilon(n(F))$ when $n(x) = J(x, 0)$ is involutive. -/
theorem upperClasses_eq_lowerClasses_neg {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    (hinv : Function.Involutive (naturalNegation J)) (θ : U → U → I) (F : U → I) :
    upperClasses T θ F = lowerClasses J θ (fun x ↦ naturalNegation J (F x)) := by
  ext E
  simp only [mem_upperClasses_iff, mem_lowerClasses_iff, upperClass_eq_lowerClass_neg hID hinv θ F]

/-- Dual factor-set identity (`\label{lem:assertions}`(v)):
$U / \varepsilon(G) = U / E(n(G))$ when $n(x) = J(x, 0)$ is involutive. -/
theorem lowerClasses_eq_upperClasses_neg {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    (hinv : Function.Involutive (naturalNegation J)) (θ : U → U → I) (G : U → I) :
    lowerClasses J θ G = upperClasses T θ (fun x ↦ naturalNegation J (G x)) := by
  rw [upperClasses_eq_lowerClasses_neg hID hinv]
  have hnn : (fun x ↦ naturalNegation J (naturalNegation J (G x))) = G :=
    funext fun x ↦ hinv (G x)
  rw [hnn]

/-- Lemma 4.1(v), factor-order identity (`\label{lem:assertions}`, `rough.tex:647–649`):
${\le_{R(F)}} = {\le_{\varrho(n(F))}}$ when $n(x) = J(x, 0)$ is involutive. -/
theorem upperFactorLE_eq_lowerFactorLE_neg {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    (hinv : Function.Involutive (naturalNegation J)) (θ : U → U → I) (F : U → I) :
    upperFactorLE T θ F = lowerFactorLE J θ (fun x ↦ naturalNegation J (F x)) := by
  funext E₁ E₂
  simp only [upperFactorLE_iff, lowerFactorLE_iff,
    upperQuasiorder_eq_lowerQuasiorder_neg hID hinv θ F]

/-- Lemma 4.1(v), maximal-class equivalence (`\label{lem:assertions}`, `rough.tex:605–606`):
when $n(x) = J(x, 0)$ is involutive, $E$ is a maximal $E(F)$ class iff $E$ is a maximal
$\varepsilon(n(F))$ class. -/
theorem isMaxUpperClass_iff_isMaxLowerClass_neg {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) (hinv : Function.Involutive (naturalNegation J))
    (θ : U → U → I) (F : U → I) (E : Set U) :
    IsMaxUpperClass T θ F E ↔
      IsMaxLowerClass J θ (fun x ↦ naturalNegation J (F x)) E := by
  simp only [isMaxUpperClass_iff, isMaxLowerClass_iff,
    upperClasses_eq_lowerClasses_neg hID hinv θ F,
    upperFactorLE_eq_lowerFactorLE_neg hID hinv θ F]

/-- Dual maximal-class equivalence (`\label{lem:assertions}`(v)): when $n(x) = J(x, 0)$ is
involutive, $\mathcal{E}$ is a maximal $\varepsilon(G)$ class iff $\mathcal{E}$ is a maximal
$E(n(G))$ class. -/
theorem isMaxLowerClass_iff_isMaxUpperClass_neg {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) (hinv : Function.Involutive (naturalNegation J))
    (θ : U → U → I) (G : U → I) (ℰ : Set U) :
    IsMaxLowerClass J θ G ℰ ↔
      IsMaxUpperClass T θ (fun x ↦ naturalNegation J (G x)) ℰ := by
  rw [isMaxUpperClass_iff_isMaxLowerClass_neg hID hinv]
  have hnn : (fun x ↦ naturalNegation J (naturalNegation J (G x))) = G :=
    funext fun x ↦ hinv (G x)
  rw [hnn]

end Lemma41

section Corollary42

variable {U : Type*}

/-- Fixed-point form of Corollary 4.2(i) (`\label{cor:assertions}`, `rough.tex:659–661`): if a
maximal $E(F)$ class $E$ and a maximal $\varepsilon(G)$ class $\mathcal{E}$ intersect, then
$E \subseteq \mathcal{E}$ or $\mathcal{E} \subseteq E$. -/
theorem maxUpperClass_subset_or_subset_maxLowerClass_of_fix {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ) {F G : U → I}
    (hF : fuzzyUpperApprox T θ F = F) (hG : fuzzyLowerApprox J θ G = G) {E ℰ : Set U}
    (hmaxE : IsMaxUpperClass T θ F E) (hmaxℰ : IsMaxLowerClass J θ G ℰ)
    (hinter : (E ∩ ℰ).Nonempty) : E ⊆ ℰ ∨ ℰ ⊆ E := by
  rcases hinter with ⟨a, haE, haℰ⟩
  by_contra hnot
  rcases not_or.mp hnot with ⟨hn1, hn2⟩
  rcases Set.not_subset.mp hn1 with ⟨b, hbE, hbℰ⟩
  rcases Set.not_subset.mp hn2 with ⟨c, hcℰ, hcE⟩
  have h1 := (maxUpperClass_lt_and_rel_lt_of_fix T hθ hF hmaxE haE hbE hcE).2.2.2
  have h2 := (maxLowerClass_lt_and_rel_lt_of_fix hID hθ hG hmaxℰ haℰ hcℰ hbℰ).2.2.2
  exact lt_asymm h1 h2

/-- Corollary 4.2(i) (`\label{cor:assertions}`, `rough.tex:659–661`): for
$F = \overline{\theta}_T(f)$ and $G = \underline{\theta}_J(g)$, any intersecting maximal $E(F)$
class $E$ and maximal $\varepsilon(G)$ class $\mathcal{E}$ satisfy $E \subseteq \mathcal{E}$ or
$\mathcal{E} \subseteq E$. -/
theorem maxUpperClass_subset_or_subset_maxLowerClass {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ) {f g F G : U → I}
    (hF : F = fuzzyUpperApprox T θ f) (hG : G = fuzzyLowerApprox J θ g) {E ℰ : Set U}
    (hmaxE : IsMaxUpperClass T θ F E) (hmaxℰ : IsMaxLowerClass J θ G ℰ)
    (hinter : (E ∩ ℰ).Nonempty) : E ⊆ ℰ ∨ ℰ ⊆ E :=
  maxUpperClass_subset_or_subset_maxLowerClass_of_fix hID hθ
    (hF ▸ hID.fuzzyUpperApprox_idem hθ.isTQuasiorder f)
    (hG ▸ hID.fuzzyLowerApprox_idem hθ.isTQuasiorder g) hmaxE hmaxℰ hinter

/-- Fixed-point form of Corollary 4.2(ii) (`\label{cor:assertions}`, `rough.tex:663–664`): over a
fuzzy similarity relation $\theta$, if $E \in U / E(F)$ and $\mathcal{E} \in U / \varepsilon(G)$
intersect, then $(x, y) \in R(F)$ or $(y, x) \in \varrho(G)$ for all $x \in E$ and
$y \in \mathcal{E}$ (without requiring maximality of $E$ or $\mathcal{E}$). -/
theorem upperQuasiorder_or_lowerQuasiorder_of_inter_nonempty_of_fix {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsSimilarity θ) {F G : U → I}
    (hF : fuzzyUpperApprox T θ F = F) (hG : fuzzyLowerApprox J θ G = G) {E ℰ : Set U}
    (hE : E ∈ upperClasses T θ F) (hℰ : ℰ ∈ lowerClasses J θ G) (hinter : (E ∩ ℰ).Nonempty)
    {x y : U} (hx : x ∈ E) (hy : y ∈ ℰ) :
    upperQuasiorder T θ F x y ∨ lowerQuasiorder J θ G y x := by
  have hθT := hθ.isTSimilarity T
  have hsymm := isFuzzySymmetric_iff.mp (isTSimilarity_iff.mp hθT).2.1
  rcases hinter with ⟨a, haE, haℰ⟩
  by_contra hnot
  rcases not_or.mp hnot with ⟨hnF, hnG⟩
  have hlt1 : θ x y < θ x a := by
    by_contra hge1
    have hle1 : θ x a ≤ θ x y := not_lt.mp hge1
    have hpF := isPreorder_upperQuasiorder_of_fix T hθT.isTQuasiorder hF
    have hFxFa := (upperClass_eq_and_le_rel_of_fix T hθT hF hE hx haE).1
    have ha_mem : a ∈ upperClass T θ F x := (upperClass_eq_of_mem hpF hE hx).symm ▸ haE
    have hxa_q : F x = T (θ x a) (F a) :=
      upperQuasiorder_iff.mp (upperEquiv_iff.mp (mem_upperClass_iff.mp ha_mem)).1
    have hFxy : F x ≤ F y := calc
      F x = T (θ x a) (F a) := hxa_q
      _ ≤ T (θ x y) (F x) := T.mono hle1 hFxFa.ge
      _ = T (θ y x) (F x) := by rw [hsymm x y]
      _ ≤ F y := mul_le_of_fuzzyUpperApprox_eq hF y x
    have hge_xy : F x ≤ T (θ x y) (F y) := calc
      F x = T (θ x a) (F a) := hxa_q
      _ ≤ T (θ x y) (F y) := T.mono hle1 (hFxFa.symm.trans_le hFxy)
    exact hnF (upperQuasiorder_iff.mpr
      (le_antisymm hge_xy (mul_le_of_fuzzyUpperApprox_eq hF x y)))
  have hlt2 : θ y x < θ y a := by
    by_contra hge2
    have hle2 : θ y a ≤ θ y x := not_lt.mp hge2
    have hJ := hID.isFuzzyImplication
    have hpG := isPreorder_lowerQuasiorder_of_fix hID hθT.isTQuasiorder hG
    have hGyGa := (lowerClass_eq_and_neg_rel_le_of_fix hID hθT hG hℰ hy haℰ).1
    have ha_mem : a ∈ lowerClass J θ G y := (lowerClass_eq_of_mem hpG hℰ hy).symm ▸ haℰ
    have hya_q : G y = J (θ y a) (G a) :=
      lowerQuasiorder_iff.mp (lowerEquiv_iff.mp (mem_lowerClass_iff.mp ha_mem)).1
    have hGxy : G x ≤ G y := calc
      G x ≤ J (θ x y) (G y) := le_imp_of_fuzzyLowerApprox_eq hG x y
      _ = J (θ y x) (G a) := by rw [hsymm x y, hGyGa]
      _ ≤ J (θ y a) (G a) := hJ.anti_left (G a) hle2
      _ = G y := hya_q.symm
    have hle_yx : J (θ y x) (G x) ≤ G y := calc
      J (θ y x) (G x) ≤ J (θ y a) (G x) := hJ.anti_left (G x) hle2
      _ ≤ J (θ y a) (G a) := hJ.mono_right (θ y a) (hGxy.trans hGyGa.le)
      _ = G y := hya_q.symm
    exact hnG (lowerQuasiorder_iff.mpr
      (le_antisymm (le_imp_of_fuzzyLowerApprox_eq hG y x) hle_yx))
  have hlt2' : θ x y < θ a y := by rwa [hsymm y x, hsymm y a] at hlt2
  have htrans :=
    isTTransitive_iff.mp (isTSimilarity_iff.mp (isSimilarity_iff.mp hθ)).2.2 x a y
  rw [TNorm.godel_apply] at htrans
  exact (lt_min hlt1 hlt2').not_ge htrans

/-- Corollary 4.2(ii) (`\label{cor:assertions}`, `rough.tex:663–664`): for
$F = \overline{\theta}_T(f)$, $G = \underline{\theta}_J(g)$, and a similarity relation $\theta$,
if $E \in U / E(F)$ and $\mathcal{E} \in U / \varepsilon(G)$ intersect, then $(x, y) \in R(F)$ or
$(y, x) \in \varrho(G)$ holds for all $x \in E$ and $y \in \mathcal{E}$. -/
theorem upperQuasiorder_or_lowerQuasiorder_of_inter_nonempty {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsSimilarity θ) {f g F G : U → I}
    (hF : F = fuzzyUpperApprox T θ f) (hG : G = fuzzyLowerApprox J θ g) {E ℰ : Set U}
    (hE : E ∈ upperClasses T θ F) (hℰ : ℰ ∈ lowerClasses J θ G) (hinter : (E ∩ ℰ).Nonempty)
    {x y : U} (hx : x ∈ E) (hy : y ∈ ℰ) :
    upperQuasiorder T θ F x y ∨ lowerQuasiorder J θ G y x :=
  upperQuasiorder_or_lowerQuasiorder_of_inter_nonempty_of_fix hID hθ
    (hF ▸ hID.fuzzyUpperApprox_idem (hθ.isTQuasiorder T) f)
    (hG ▸ hID.fuzzyLowerApprox_idem (hθ.isTQuasiorder T) g) hE hℰ hinter hx hy

end Corollary42

section PosetChainsAndRecovery

variable {U : Type*}

/-- Fixed-point form of Proposition 4.3(i) (`\label{prop:twodiffeqclass}`, `rough.tex:687–689`):
for distinct $E(F)$ classes $E_1 \ne E_2$ with $E_1 \le_{R(F)} E_2$, $F(a_1) < F(a_2)$ for all
$a_1 \in E_1$ and $a_2 \in E_2$. -/
theorem lt_of_upperFactorLE_of_ne_of_fix (T : TNorm) {θ : U → U → I} (hθ : IsTSimilarity T θ)
    {F : U → I} (hF : fuzzyUpperApprox T θ F = F) {E₁ E₂ : Set U}
    (hE₁ : E₁ ∈ upperClasses T θ F) (hE₂ : E₂ ∈ upperClasses T θ F) (hne : E₁ ≠ E₂)
    (hle : upperFactorLE T θ F E₁ E₂) {a₁ a₂ : U} (ha₁ : a₁ ∈ E₁) (ha₂ : a₂ ∈ E₂) :
    F a₁ < F a₂ := by
  have hp := isPreorder_upperQuasiorder_of_fix T hθ.isTQuasiorder hF
  have hsymm := isFuzzySymmetric_iff.mp (isTSimilarity_iff.mp hθ).2.1 a₁ a₂
  have hab := (upperFactorLE_iff_forall hp hE₁ hE₂).mp hle a₁ ha₁ a₂ ha₂
  have hFa := upperQuasiorder_iff.mp hab
  refine lt_of_le_of_ne (hFa.trans_le (T.le_right _ _)) fun heq ↦ hne ?_
  have hba : upperQuasiorder T θ F a₂ a₁ := upperQuasiorder_iff.mpr <| by
    calc
      F a₂ = F a₁ := heq.symm
      _ = T (θ a₁ a₂) (F a₂) := hFa
      _ = T (θ a₂ a₁) (F a₁) := by rw [hsymm, ← heq]
  exact upperFactorLE_antisymm hp hE₁ hE₂ hle (upperFactorLE_iff.mpr ⟨a₂, ha₂, a₁, ha₁, hba⟩)

/-- Proposition 4.3(i) (`\label{prop:twodiffeqclass}`, `rough.tex:687–689`): for
$F = \overline{\theta}_T(f)$ and distinct $E(F)$ classes $E_1 \ne E_2$ with
$E_1 \le_{R(F)} E_2$, $F(a_1) < F(a_2)$ holds for all $a_1 \in E_1$ and $a_2 \in E_2$. -/
theorem lt_of_upperFactorLE_of_ne {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) {f F : U → I} (hF : F = fuzzyUpperApprox T θ f)
    {E₁ E₂ : Set U} (hE₁ : E₁ ∈ upperClasses T θ F) (hE₂ : E₂ ∈ upperClasses T θ F)
    (hne : E₁ ≠ E₂) (hle : upperFactorLE T θ F E₁ E₂) {a₁ a₂ : U} (ha₁ : a₁ ∈ E₁)
    (ha₂ : a₂ ∈ E₂) : F a₁ < F a₂ :=
  lt_of_upperFactorLE_of_ne_of_fix T hθ
    (hF ▸ hID.fuzzyUpperApprox_idem hθ.isTQuasiorder f) hE₁ hE₂ hne hle ha₁ ha₂

/-- Fixed-point form of Proposition 4.3(ii) (`\label{prop:twodiffeqclass}`, `rough.tex:691–694`):
for distinct $\varepsilon(G)$ classes $\mathcal{E}_1 \ne \mathcal{E}_2$ with
$\mathcal{E}_1 \le_{\varrho(G)} \mathcal{E}_2$, $G(b_2) < G(b_1)$ for all $b_1 \in \mathcal{E}_1$
and $b_2 \in \mathcal{E}_2$. -/
theorem gt_of_lowerFactorLE_of_ne_of_fix {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) {G : U → I} (hG : fuzzyLowerApprox J θ G = G)
    {ℰ₁ ℰ₂ : Set U} (hℰ₁ : ℰ₁ ∈ lowerClasses J θ G) (hℰ₂ : ℰ₂ ∈ lowerClasses J θ G)
    (hne : ℰ₁ ≠ ℰ₂) (hle : lowerFactorLE J θ G ℰ₁ ℰ₂) {b₁ b₂ : U} (hb₁ : b₁ ∈ ℰ₁)
    (hb₂ : b₂ ∈ ℰ₂) : G b₂ < G b₁ := by
  have hp := isPreorder_lowerQuasiorder_of_fix hID hθ.isTQuasiorder hG
  have hsymm := isFuzzySymmetric_iff.mp (isTSimilarity_iff.mp hθ).2.1 b₁ b₂
  have hab := (lowerFactorLE_iff_forall hp hℰ₁ hℰ₂).mp hle b₁ hb₁ b₂ hb₂
  have hGb := lowerQuasiorder_iff.mp hab
  have hle_val : G b₂ ≤ G b₁ := by
    calc
      G b₂ = J 1 (G b₂) := (hasLeftNeutrality_iff.mp hID.hasLeftNeutrality (G b₂)).symm
      _ ≤ J (θ b₁ b₂) (G b₂) :=
        hID.isFuzzyImplication.anti_left (G b₂) (unitInterval.le_one (θ b₁ b₂))
      _ = G b₁ := hGb.symm
  refine lt_of_le_of_ne hle_val fun heq ↦ hne ?_
  have hba : lowerQuasiorder J θ G b₂ b₁ := lowerQuasiorder_iff.mpr <| by
    calc
      G b₂ = G b₁ := heq
      _ = J (θ b₁ b₂) (G b₂) := hGb
      _ = J (θ b₂ b₁) (G b₁) := by rw [hsymm, heq]
  exact lowerFactorLE_antisymm hp hℰ₁ hℰ₂ hle (lowerFactorLE_iff.mpr ⟨b₂, hb₂, b₁, hb₁, hba⟩)

/-- Proposition 4.3(ii) (`\label{prop:twodiffeqclass}`, `rough.tex:691–694`): for
$G = \underline{\theta}_J(g)$ and distinct $\varepsilon(G)$ classes
$\mathcal{E}_1 \ne \mathcal{E}_2$ with $\mathcal{E}_1 \le_{\varrho(G)} \mathcal{E}_2$,
$G(b_2) < G(b_1)$ holds for all $b_1 \in \mathcal{E}_1$ and $b_2 \in \mathcal{E}_2$. -/
theorem gt_of_lowerFactorLE_of_ne {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) {g G : U → I} (hG : G = fuzzyLowerApprox J θ g)
    {ℰ₁ ℰ₂ : Set U} (hℰ₁ : ℰ₁ ∈ lowerClasses J θ G) (hℰ₂ : ℰ₂ ∈ lowerClasses J θ G)
    (hne : ℰ₁ ≠ ℰ₂) (hle : lowerFactorLE J θ G ℰ₁ ℰ₂) {b₁ b₂ : U} (hb₁ : b₁ ∈ ℰ₁)
    (hb₂ : b₂ ∈ ℰ₂) : G b₂ < G b₁ :=
  gt_of_lowerFactorLE_of_ne_of_fix hID hθ
    (hG ▸ hID.fuzzyLowerApprox_idem hθ.isTQuasiorder g) hℰ₁ hℰ₂ hne hle hb₁ hb₂

/-- Fixed-point form of Corollary 4.4, upper part (`\label{cor:maxeqclexists}`,
`rough.tex:719–727`): if $\overline{\theta}_T(F) = F$ and $F$ has finite range, then every
$E \in U / E(F)$ lies below a maximal $E(F)$ class $E_M$. -/
theorem exists_maxUpperClass_ge_of_fix (T : TNorm) {θ : U → U → I} (hθ : IsTSimilarity T θ)
    {F : U → I} (hF : fuzzyUpperApprox T θ F = F) (hFfin : (Set.range F).Finite) {E : Set U}
    (hE : E ∈ upperClasses T θ F) :
    ∃ E_M, IsMaxUpperClass T θ F E_M ∧ upperFactorLE T θ F E E_M := by
  have hp := isPreorder_upperQuasiorder_of_fix T hθ.isTQuasiorder hF
  set S : Set I :=
    {v : I | ∃ E' ∈ upperClasses T θ F, upperFactorLE T θ F E E' ∧ ∃ x ∈ E', F x = v}
  have hSfin : S.Finite := hFfin.subset fun v hv ↦ by
    rcases hv with ⟨_, _, _, x, _, rfl⟩
    exact ⟨x, rfl⟩
  rcases upperClass_nonempty_of_mem hp hE with ⟨a, ha⟩
  have hSne : S.Nonempty := ⟨F a, E, hE, upperFactorLE_refl hp hE, a, ha, rfl⟩
  set v_M : I := hSfin.toFinset.max' (hSfin.toFinset_nonempty.mpr hSne)
  have hvM_mem : v_M ∈ S := hSfin.mem_toFinset.mp (Finset.max'_mem _ _)
  rcases hvM_mem with ⟨E_M, hEM, hE_EM, x_M, hxM, hvM⟩
  refine ⟨E_M, isMaxUpperClass_iff.mpr ⟨hEM, fun E' hE' hle ↦ ?_⟩, hE_EM⟩
  by_contra hne
  rcases upperClass_nonempty_of_mem hp hE' with ⟨y, hy⟩
  have hlt : v_M < F y :=
    hvM ▸ lt_of_upperFactorLE_of_ne_of_fix T hθ hF hEM hE' hne hle hxM hy
  have hy_mem : F y ∈ S :=
    ⟨E', hE', upperFactorLE_trans hp hE hEM hE' hE_EM hle, y, hy, rfl⟩
  exact hlt.not_ge (Finset.le_max' _ (F y) (hSfin.mem_toFinset.mpr hy_mem))

/-- Corollary 4.4, upper part (`\label{cor:maxeqclexists}`, `rough.tex:719–727`): when $\theta$ and
$f$ have finite ranges and $F = \overline{\theta}_T(f)$, every $E \in U / E(F)$ satisfies
$E \le_{R(F)} E_M$ for some maximal $E(F)$ class $E_M$. -/
theorem exists_maxUpperClass_ge {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) (hθfin : (Set.range (Function.uncurry θ)).Finite)
    {f F : U → I} (hf : (Set.range f).Finite) (hF : F = fuzzyUpperApprox T θ f) {E : Set U}
    (hE : E ∈ upperClasses T θ F) :
    ∃ E_M, IsMaxUpperClass T θ F E_M ∧ upperFactorLE T θ F E E_M :=
  exists_maxUpperClass_ge_of_fix T hθ
    (hF ▸ hID.fuzzyUpperApprox_idem hθ.isTQuasiorder f)
    (hF ▸ finite_range_fuzzyUpperApprox T hθfin hf) hE

/-- Fixed-point form of Corollary 4.4, lower part (`\label{cor:maxeqclexists}`,
`rough.tex:719–727`): if $\underline{\theta}_J(G) = G$ and $G$ has finite range, then every
$\mathcal{E} \in U / \varepsilon(G)$ lies below a maximal $\varepsilon(G)$ class
$\mathcal{E}_M$. -/
theorem exists_maxLowerClass_ge_of_fix {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) {G : U → I} (hG : fuzzyLowerApprox J θ G = G)
    (hGfin : (Set.range G).Finite) {ℰ : Set U} (hℰ : ℰ ∈ lowerClasses J θ G) :
    ∃ ℰ_M, IsMaxLowerClass J θ G ℰ_M ∧ lowerFactorLE J θ G ℰ ℰ_M := by
  have hp := isPreorder_lowerQuasiorder_of_fix hID hθ.isTQuasiorder hG
  set S : Set I :=
    {v : I | ∃ ℰ' ∈ lowerClasses J θ G, lowerFactorLE J θ G ℰ ℰ' ∧ ∃ x ∈ ℰ', G x = v}
  have hSfin : S.Finite := hGfin.subset fun v hv ↦ by
    rcases hv with ⟨_, _, _, x, _, rfl⟩
    exact ⟨x, rfl⟩
  rcases lowerClass_nonempty_of_mem hp hℰ with ⟨a, ha⟩
  have hSne : S.Nonempty := ⟨G a, ℰ, hℰ, lowerFactorLE_refl hp hℰ, a, ha, rfl⟩
  set v_M : I := hSfin.toFinset.min' (hSfin.toFinset_nonempty.mpr hSne)
  have hvM_mem : v_M ∈ S := hSfin.mem_toFinset.mp (Finset.min'_mem _ _)
  rcases hvM_mem with ⟨ℰ_M, hℰM, hℰ_ℰM, x_M, hxM, hvM⟩
  refine ⟨ℰ_M, isMaxLowerClass_iff.mpr ⟨hℰM, fun ℰ' hℰ' hle ↦ ?_⟩, hℰ_ℰM⟩
  by_contra hne
  rcases lowerClass_nonempty_of_mem hp hℰ' with ⟨y, hy⟩
  have hlt : G y < v_M :=
    hvM ▸ gt_of_lowerFactorLE_of_ne_of_fix hID hθ hG hℰM hℰ' hne hle hxM hy
  have hy_mem : G y ∈ S :=
    ⟨ℰ', hℰ', lowerFactorLE_trans hp hℰ hℰM hℰ' hℰ_ℰM hle, y, hy, rfl⟩
  exact hlt.not_ge (Finset.min'_le _ (G y) (hSfin.mem_toFinset.mpr hy_mem))

/-- Corollary 4.4, lower part (`\label{cor:maxeqclexists}`, `rough.tex:719–727`): when $\theta$ and
$g$ have finite ranges and $G = \underline{\theta}_J(g)$, every $\mathcal{E} \in U / \varepsilon(G)$
satisfies $\mathcal{E} \le_{\varrho(G)} \mathcal{E}_M$ for some maximal $\varepsilon(G)$ class
$\mathcal{E}_M$. -/
theorem exists_maxLowerClass_ge {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) (hθfin : (Set.range (Function.uncurry θ)).Finite)
    {g G : U → I} (hg : (Set.range g).Finite) (hG : G = fuzzyLowerApprox J θ g) {ℰ : Set U}
    (hℰ : ℰ ∈ lowerClasses J θ G) :
    ∃ ℰ_M, IsMaxLowerClass J θ G ℰ_M ∧ lowerFactorLE J θ G ℰ ℰ_M :=
  exists_maxLowerClass_ge_of_fix hID hθ
    (hG ▸ hID.fuzzyLowerApprox_idem hθ.isTQuasiorder g)
    (hG ▸ finite_range_fuzzyLowerApprox J hθfin hg) hℰ

/-- Fixed-point form of Proposition 4.5(i) (`\label{prop:hufuhvgv}`, `rough.tex:751–753`): if
$\overline{\theta}_T(F) = F$, $F$ has finite range, $h \le F$, and every maximal $E(F)$ class
contains an element $u$ with $h(u) = F(u)$, then $\overline{\theta}_T(h) = F$. -/
theorem fuzzyUpperApprox_eq_of_forall_maxUpperClass_of_fix (T : TNorm) {θ : U → U → I}
    (hθ : IsTSimilarity T θ) {F h : U → I} (hF : fuzzyUpperApprox T θ F = F)
    (hFfin : (Set.range F).Finite) (hle : h ≤ F)
    (hmax : ∀ E_M, IsMaxUpperClass T θ F E_M → ∃ u ∈ E_M, h u = F u) :
    fuzzyUpperApprox T θ h = F := by
  have hp := isPreorder_upperQuasiorder_of_fix T hθ.isTQuasiorder hF
  funext x
  have hEx : upperClass T θ F x ∈ upperClasses T θ F := mem_upperClasses_iff.mpr ⟨x, rfl⟩
  rcases exists_maxUpperClass_ge_of_fix T hθ hF hFfin hEx with ⟨E_M, hEM_max, hle_EM⟩
  rcases hmax E_M hEM_max with ⟨u, hu_mem, hu_eq⟩
  have hxu : upperQuasiorder T θ F x u :=
    (upperFactorLE_iff_forall hp hEx (isMaxUpperClass_iff.mp hEM_max).1).mp hle_EM x
      (mem_upperClass_self ⟨hp.refl⟩ x) u hu_mem
  exact fuzzyUpperApprox_eq_at_of_upperQuasiorder T hF hxu hle hu_eq

/-- Proposition 4.5(i) (`\label{prop:hufuhvgv}`, `rough.tex:751–753`): when $\theta$ and $f$ have
finite ranges, $F = \overline{\theta}_T(f)$, $h \le F$, and every maximal $E(F)$ class $E_M$
contains $u \in E_M$ with $h(u) = F(u)$, we have $\overline{\theta}_T(h) = F$. -/
theorem fuzzyUpperApprox_eq_of_forall_maxUpperClass {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {f F h : U → I} (hf : (Set.range f).Finite)
    (hF : F = fuzzyUpperApprox T θ f) (hle : h ≤ F)
    (hmax : ∀ E_M, IsMaxUpperClass T θ F E_M → ∃ u ∈ E_M, h u = F u) :
    fuzzyUpperApprox T θ h = F :=
  fuzzyUpperApprox_eq_of_forall_maxUpperClass_of_fix T hθ
    (hF ▸ hID.fuzzyUpperApprox_idem hθ.isTQuasiorder f)
    (hF ▸ finite_range_fuzzyUpperApprox T hθfin hf) hle hmax

/-- Fixed-point form of Proposition 4.5(ii) (`\label{prop:hufuhvgv}`, `rough.tex:755–757`): if
$\underline{\theta}_J(G) = G$, $G$ has finite range, $G \le h$, and every maximal $\varepsilon(G)$
class contains an element $v$ with $h(v) = G(v)$, then $\underline{\theta}_J(h) = G$. -/
theorem fuzzyLowerApprox_eq_of_forall_maxLowerClass_of_fix {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ) {G h : U → I}
    (hG : fuzzyLowerApprox J θ G = G) (hGfin : (Set.range G).Finite) (hge : G ≤ h)
    (hmax : ∀ ℰ_M, IsMaxLowerClass J θ G ℰ_M → ∃ v ∈ ℰ_M, h v = G v) :
    fuzzyLowerApprox J θ h = G := by
  have hp := isPreorder_lowerQuasiorder_of_fix hID hθ.isTQuasiorder hG
  funext x
  have hℰx : lowerClass J θ G x ∈ lowerClasses J θ G := mem_lowerClasses_iff.mpr ⟨x, rfl⟩
  rcases exists_maxLowerClass_ge_of_fix hID hθ hG hGfin hℰx with ⟨ℰ_M, hℰM_max, hle_ℰM⟩
  rcases hmax ℰ_M hℰM_max with ⟨v, hv_mem, hv_eq⟩
  have hxv : lowerQuasiorder J θ G x v :=
    (lowerFactorLE_iff_forall hp hℰx (isMaxLowerClass_iff.mp hℰM_max).1).mp hle_ℰM x
      (mem_lowerClass_self ⟨hp.refl⟩ x) v hv_mem
  exact fuzzyLowerApprox_eq_at_of_lowerQuasiorder hID.isFuzzyImplication hG hxv hge hv_eq

/-- Proposition 4.5(ii) (`\label{prop:hufuhvgv}`, `rough.tex:755–757`): when $\theta$ and $g$ have
finite ranges, $G = \underline{\theta}_J(g)$, $G \le h$, and every maximal $\varepsilon(G)$ class
$\mathcal{E}_M$ contains $v \in \mathcal{E}_M$ with $h(v) = G(v)$, we have
$\underline{\theta}_J(h) = G$. -/
theorem fuzzyLowerApprox_eq_of_forall_maxLowerClass {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {g G h : U → I} (hg : (Set.range g).Finite)
    (hG : G = fuzzyLowerApprox J θ g) (hge : G ≤ h)
    (hmax : ∀ ℰ_M, IsMaxLowerClass J θ G ℰ_M → ∃ v ∈ ℰ_M, h v = G v) :
    fuzzyLowerApprox J θ h = G :=
  fuzzyLowerApprox_eq_of_forall_maxLowerClass_of_fix hID hθ
    (hG ▸ hID.fuzzyLowerApprox_idem hθ.isTQuasiorder g)
    (hG ▸ finite_range_fuzzyLowerApprox J hθfin hg) hge hmax

end PosetChainsAndRecovery

section MaxMinOnMaximalClasses

variable {U : Type*}

/-- Proposition 4.6(i), greatest-element form (`\label{prop:famaxfy}`, `rough.tex:777–780`): when
$\theta$ and $f$ have finite ranges, $F = \overline{\theta}_T(f)$, and $E$ is a maximal $E(F)$
class, $F(a) = \max \{f(y) \mid y \in E\}$ (i.e. `IsGreatest (f '' E) (F a)`) for every $a \in E$.
-/
theorem isGreatest_image_of_isMaxUpperClass {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) (hθfin : (Set.range (Function.uncurry θ)).Finite)
    {f F : U → I} (hf : (Set.range f).Finite) (hF : F = fuzzyUpperApprox T θ f) {E : Set U}
    (hmax : IsMaxUpperClass T θ F E) {a : U} (ha : a ∈ E) : IsGreatest (f '' E) (F a) := by
  have hFix : fuzzyUpperApprox T θ F = F := hF ▸ hID.fuzzyUpperApprox_idem hθ.isTQuasiorder f
  have hf_le : f ≤ F := hF ▸ self_le_fuzzyUpperApprox T (isTSimilarity_iff.mp hθ).1 f
  have hE := (isMaxUpperClass_iff.mp hmax).1
  refine ⟨?_, ?_⟩
  · set C : Set I := Set.range fun y : U ↦ T (θ a y) (f y)
    have hCfin : C.Finite := ((hθfin.prod hf).image fun p : I × I ↦ T p.1 p.2).subset ?_
    · have hCne : C.Nonempty := ⟨T (θ a a) (f a), a, rfl⟩
      set m : I := hCfin.toFinset.max' (hCfin.toFinset_nonempty.mpr hCne)
      have hm_mem : m ∈ C := hCfin.mem_toFinset.mp (Finset.max'_mem _ _)
      have hsSup_eq : sSup C = m := le_antisymm
        (sSup_le fun v hv ↦ Finset.le_max' _ v (hCfin.mem_toFinset.mpr hv))
        (le_sSup hm_mem)
      have hFa_eq : F a = m := by
        rw [hF, fuzzyUpperApprox_eq_sSup, hsSup_eq]
      rcases hm_mem with ⟨u, hu_eq⟩
      rw [← hFa_eq] at hu_eq
      have huE : u ∈ E := by
        by_contra hu_not
        have hlt := (maxUpperClass_lt_and_rel_lt_of_fix T hθ hFix hmax ha ha hu_not).1
        have hle_mul : F a ≤ T (θ a u) (F u) :=
          hu_eq.symm.trans_le (T.mono_right (θ a u) (hf_le u))
        exact hlt.not_ge hle_mul
      have hFaFu := (upperClass_eq_and_le_rel_of_fix T hθ hFix hE ha huE).1
      have hfu_eq : f u = F a := le_antisymm
        ((hf_le u).trans_eq hFaFu.symm)
        (hu_eq.symm.trans_le (T.le_right (θ a u) (f u)))
      exact ⟨u, huE, hfu_eq⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨(θ a y, f y), ⟨⟨(a, y), rfl⟩, ⟨y, rfl⟩⟩, rfl⟩
  · rintro _ ⟨y, hyE, rfl⟩
    exact (hf_le y).trans_eq (upperClass_eq_and_le_rel_of_fix T hθ hFix hE ha hyE).1.symm

/-- Proposition 4.6(i), supremum form (`\label{prop:famaxfy}`, `rough.tex:777–780`): for a maximal
$E(F)$ class $E$ and $a \in E$, $F(a) = \sup \{f(y) \mid y \in E\}$. -/
theorem eq_sSup_image_of_isMaxUpperClass {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) (hθfin : (Set.range (Function.uncurry θ)).Finite)
    {f F : U → I} (hf : (Set.range f).Finite) (hF : F = fuzzyUpperApprox T θ f) {E : Set U}
    (hmax : IsMaxUpperClass T θ F E) {a : U} (ha : a ∈ E) : F a = sSup (f '' E) := by
  have hg := isGreatest_image_of_isMaxUpperClass hID hθ hθfin hf hF hmax ha
  exact le_antisymm (le_sSup hg.1) (sSup_le fun _ hy ↦ hg.2 hy)

/-- Proposition 4.6(ii), least-element form (`\label{prop:famaxfy}`, `rough.tex:782–785`): when
$\theta$ and $g$ have finite ranges, $G = \underline{\theta}_J(g)$, and $\mathcal{E}$ is a maximal
$\varepsilon(G)$ class, $G(a) = \min \{g(y) \mid y \in \mathcal{E}\}$ (i.e.
`IsLeast (g '' ℰ) (G a)`) for every $a \in \mathcal{E}$. -/
theorem isLeast_image_of_isMaxLowerClass {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) (hθfin : (Set.range (Function.uncurry θ)).Finite)
    {g G : U → I} (hg : (Set.range g).Finite) (hG : G = fuzzyLowerApprox J θ g) {ℰ : Set U}
    (hmax : IsMaxLowerClass J θ G ℰ) {a : U} (ha : a ∈ ℰ) : IsLeast (g '' ℰ) (G a) := by
  have hFix : fuzzyLowerApprox J θ G = G := hG ▸ hID.fuzzyLowerApprox_idem hθ.isTQuasiorder g
  have hJ := hID.isFuzzyImplication
  have hb := hasLeftNeutrality_iff.mp hID.hasLeftNeutrality
  have hg_ge : G ≤ g :=
    hG ▸ fuzzyLowerApprox_le_self hID.hasLeftNeutrality (isTSimilarity_iff.mp hθ).1 g
  have hℰ := (isMaxLowerClass_iff.mp hmax).1
  refine ⟨?_, ?_⟩
  · set D : Set I := Set.range fun y : U ↦ J (θ a y) (g y)
    have hDfin : D.Finite := ((hθfin.prod hg).image fun p : I × I ↦ J p.1 p.2).subset ?_
    · have hDne : D.Nonempty := ⟨J (θ a a) (g a), a, rfl⟩
      set m : I := hDfin.toFinset.min' (hDfin.toFinset_nonempty.mpr hDne)
      have hm_mem : m ∈ D := hDfin.mem_toFinset.mp (Finset.min'_mem _ _)
      have hsInf_eq : sInf D = m := le_antisymm
        (sInf_le hm_mem)
        (le_sInf fun v hv ↦ Finset.min'_le _ v (hDfin.mem_toFinset.mpr hv))
      have hGa_eq : G a = m := by
        rw [hG, fuzzyLowerApprox_eq_sInf, hsInf_eq]
      rcases hm_mem with ⟨v, hv_eq⟩
      rw [← hGa_eq] at hv_eq
      have hvℰ : v ∈ ℰ := by
        by_contra hv_not
        have hlt := (maxLowerClass_lt_and_rel_lt_of_fix hID hθ hFix hmax ha ha hv_not).2.2.1
        have hle_imp : J (θ a v) (G v) ≤ G a :=
          (hJ.mono_right (θ a v) (hg_ge v)).trans_eq hv_eq
        exact hlt.not_ge hle_imp
      have hGaGv := (lowerClass_eq_and_neg_rel_le_of_fix hID hθ hFix hℰ ha hvℰ).1
      have hgv_le : g v ≤ G a := by
        calc
          g v = J 1 (g v) := (hb (g v)).symm
          _ ≤ J (θ a v) (g v) := hJ.anti_left (g v) (unitInterval.le_one (θ a v))
          _ = G a := hv_eq
      exact ⟨v, hvℰ, le_antisymm hgv_le (hGaGv.trans_le (hg_ge v))⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨(θ a y, g y), ⟨⟨(a, y), rfl⟩, ⟨y, rfl⟩⟩, rfl⟩
  · rintro _ ⟨y, hyℰ, rfl⟩
    exact (lowerClass_eq_and_neg_rel_le_of_fix hID hθ hFix hℰ ha hyℰ).1.trans_le (hg_ge y)

/-- Proposition 4.6(ii), infimum form (`\label{prop:famaxfy}`, `rough.tex:782–785`): for a maximal
$\varepsilon(G)$ class $\mathcal{E}$ and $a \in \mathcal{E}$,
$G(a) = \inf \{g(y) \mid y \in \mathcal{E}\}$. -/
theorem eq_sInf_image_of_isMaxLowerClass {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTSimilarity T θ) (hθfin : (Set.range (Function.uncurry θ)).Finite)
    {g G : U → I} (hg : (Set.range g).Finite) (hG : G = fuzzyLowerApprox J θ g) {ℰ : Set U}
    (hmax : IsMaxLowerClass J θ G ℰ) {a : U} (ha : a ∈ ℰ) : G a = sInf (g '' ℰ) := by
  have hl := isLeast_image_of_isMaxLowerClass hID hθ hθfin hg hG hmax ha
  exact le_antisymm (le_sInf fun _ hy ↦ hl.2 hy) (sInf_le hl.1)

/-- Corollary 4.7(i) (`\label{cor:fafagaga}`, `rough.tex:849`): if $\{a\}$ is a maximal $E(F)$
class for $F = \overline{\theta}_T(f)$ with finite-range $\theta$ and $f$, then $F(a) = f(a)$. -/
theorem apply_eq_of_isMaxUpperClass_singleton {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {f F : U → I} (hf : (Set.range f).Finite)
    (hF : F = fuzzyUpperApprox T θ f) {a : U} (hmax : IsMaxUpperClass T θ F {a}) :
    F a = f a := by
  rcases (isGreatest_image_of_isMaxUpperClass hID hθ hθfin hf hF hmax (Set.mem_singleton a)).1
    with ⟨y, hy, hfy⟩
  rw [Set.mem_singleton_iff.mp hy] at hfy
  exact hfy.symm

/-- Corollary 4.7(ii) (`\label{cor:fafagaga}`, `rough.tex:851–852`): if $\{a\}$ is a maximal
$\varepsilon(G)$ class for $G = \underline{\theta}_J(g)$ with finite-range $\theta$ and $g$, then
$G(a) = g(a)$. -/
theorem apply_eq_of_isMaxLowerClass_singleton {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {g G : U → I} (hg : (Set.range g).Finite)
    (hG : G = fuzzyLowerApprox J θ g) {a : U} (hmax : IsMaxLowerClass J θ G {a}) :
    G a = g a := by
  rcases (isLeast_image_of_isMaxLowerClass hID hθ hθfin hg hG hmax (Set.mem_singleton a)).1
    with ⟨y, hy, hgy⟩
  rw [Set.mem_singleton_iff.mp hy] at hgy
  exact hgy.symm

/-- Corollary 4.8(i) (`\label{cor:fugufvgv}`, `rough.tex:861–862`): for finite-range $\theta$ and
$f$, $F = \overline{\theta}_T(f)$, and $G = \underline{\theta}_J(f)$, if $E$ is a maximal $E(F)$
class and $\{x\}$ is a maximal $\varepsilon(G)$ class for every $x \in E$, then there exists
$u \in E$ with $F(u) = G(u)$. -/
theorem exists_eq_of_isMaxUpperClass_forall_singleton_maxLower {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {f F G : U → I} (hf : (Set.range f).Finite)
    (hF : F = fuzzyUpperApprox T θ f) (hG : G = fuzzyLowerApprox J θ f) {E : Set U}
    (hmaxE : IsMaxUpperClass T θ F E) (hsingle : ∀ x ∈ E, IsMaxLowerClass J θ G {x}) :
    ∃ u ∈ E, F u = G u := by
  have hp := isPreorder_upperQuasiorder hID hθ.isTQuasiorder hF
  have hE := (isMaxUpperClass_iff.mp hmaxE).1
  rcases upperClass_nonempty_of_mem hp hE with ⟨a, ha⟩
  rcases (isGreatest_image_of_isMaxUpperClass hID hθ hθfin hf hF hmaxE ha).1 with ⟨u, hu, hfu⟩
  have hFaFu := (upperClass_eq_and_le_rel hID hθ hF hE ha hu).1
  have hGu := apply_eq_of_isMaxLowerClass_singleton hID hθ hθfin hf hG (hsingle u hu)
  exact ⟨u, hu, hFaFu.symm.trans (hfu.symm.trans hGu.symm)⟩

/-- Corollary 4.8(ii) (`\label{cor:fugufvgv}`, `rough.tex:864–865`): for finite-range $\theta$ and
$f$, $F = \overline{\theta}_T(f)$, and $G = \underline{\theta}_J(f)$, if $\mathcal{E}$ is a maximal
$\varepsilon(G)$ class and $\{x\}$ is a maximal $E(F)$ class for every $x \in \mathcal{E}$, then
there exists $v \in \mathcal{E}$ with $F(v) = G(v)$. -/
theorem exists_eq_of_isMaxLowerClass_forall_singleton_maxUpper {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {f F G : U → I} (hf : (Set.range f).Finite)
    (hF : F = fuzzyUpperApprox T θ f) (hG : G = fuzzyLowerApprox J θ f) {ℰ : Set U}
    (hmaxℰ : IsMaxLowerClass J θ G ℰ) (hsingle : ∀ x ∈ ℰ, IsMaxUpperClass T θ F {x}) :
    ∃ v ∈ ℰ, F v = G v := by
  have hp := isPreorder_lowerQuasiorder hID hθ.isTQuasiorder hG
  have hℰ := (isMaxLowerClass_iff.mp hmaxℰ).1
  rcases lowerClass_nonempty_of_mem hp hℰ with ⟨a, ha⟩
  rcases (isLeast_image_of_isMaxLowerClass hID hθ hθfin hf hG hmaxℰ ha).1 with ⟨v, hv, hfv⟩
  have hGaGv := (lowerClass_eq_and_neg_rel_le hID hθ hG hℰ ha hv).1
  have hFv := apply_eq_of_isMaxUpperClass_singleton hID hθ hθfin hf hF (hsingle v hv)
  exact ⟨v, hv, hFv.trans (hfv.trans hGaGv)⟩

end MaxMinOnMaximalClasses

end Papers.arxiv_2309_04280
