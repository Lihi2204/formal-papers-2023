module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjeza Krakulli, Elton Pasku, "Fuzzy
   semigroups via semigroups", arXiv:2310.06728 (v1), https://arxiv.org/abs/2310.06728v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_06728/README.md.
-/

public import Papers.arxiv_2310_06728.Correspondence
public import PaperLib.GroupTheory.Semigroup.QuasiIdeal

/-!
# Fuzzy Characterizations of Regular Semigroups

Formalization of Section 4 (*Regular Semigroups*) of Anjeza Krakulli and Elton Pasku,
*Fuzzy semigroups via semigroups* (`main.tex`,
`arXiv:2310.06728v1`), proved under standard Lean axioms.

Every implication of the fuzzy analogue of Steinfeld's regularity theorem is proved faithfully
through the hypograph correspondences $\Psi|_{\mathfrak{R}(S)}$, $\Psi|_{\mathfrak{L}(S)}$, and
$\Psi|_{\mathfrak{Q}(S)}$ into the regular product semigroup $S \times ([0, 1], \wedge)$, combined
with Steinfeld's classical regularity theorem (`Semigroup.isRegular_tfae`) and the characteristic
composition identity $\chi_B \circ \chi_C = \chi_{BC}$.

## Main declarations

- `Papers.arxiv_2310_06728.fuzzyComp_fuzzyChar`,
  `Papers.arxiv_2310_06728.fuzzyComp_fuzzySubsemigroupChar`: fuzzy composition of characteristic
  functions equals the characteristic function of the pointwise product set.
- `Papers.arxiv_2310_06728.fuzzyRightIdeal_inf_leftIdeal_eq_comp_of_isRegular`,
  `Papers.arxiv_2310_06728.isRegular_of_fuzzyRightIdeal_inf_leftIdeal_eq_comp`: equivalence of
  regularity of $S$ with $f \wedge g = f \circ g$ for all fuzzy right ideals $f$ and fuzzy left
  ideals $g$.
- `Papers.arxiv_2310_06728.fuzzyRightIdeal_leftIdeal_idem_and_quasi_of_isRegular`,
  `Papers.arxiv_2310_06728.isRegular_of_fuzzyRightIdeal_leftIdeal_idem_and_quasi`: equivalence
  of regularity of $S$ with $f \circ f = f$, $g \circ g = g$, and $f \circ g$ being a fuzzy
  quasi-ideal.
- `Papers.arxiv_2310_06728.isFuzzyQuasiIdeal_fuzzyComp_of_isRegular`,
  `Papers.arxiv_2310_06728.fuzzyQuasiIdeal_comp_full_comp_of_isRegular`,
  `Papers.arxiv_2310_06728.fuzzyQuasiIdealSemigroup`,
  `Papers.arxiv_2310_06728.fuzzyQuasiIdealSemigroup_mul_apply`,
  `Papers.arxiv_2310_06728.isRegular_fuzzyQuasiIdeal`,
  `Papers.arxiv_2310_06728.isRegular_of_fuzzyQuasiIdeal_comp_full_comp`,
  `Papers.arxiv_2310_06728.isRegular_of_fuzzyQuasiIdeal_regular`: closure and regularity of
  $(\mathfrak{Q}(S), \circ)$ and the identity $q \circ S \circ q = q$.
- `Papers.arxiv_2310_06728.isRegular_fuzzy_tfae`: four-way equivalence characterizing regular
  semigroups via fuzzy one-sided ideals and fuzzy quasi-ideals.
- `Papers.arxiv_2310_06728.regular_fuzzy_tfae_perm_fin_three`,
  `Papers.arxiv_2310_06728.regular_fuzzy_tfae_rectBand_bool`,
  `Papers.arxiv_2310_06728.proper_fuzzyQuasiIdeal_rectBand_bool`,
  `Papers.arxiv_2310_06728.not_regular_fuzzy_tfae_multiplicative_nat`,
  `Papers.arxiv_2310_06728.proper_fuzzyQuasiIdeal_multiplicative_nat_not_comp_full_comp`:
  intended-domain positive, negative, and separation witnesses.

## Source correspondence

- `main.tex` (`arXiv:2310.06728v1`), Section 1 (Theorem 1.1 /
  Steinfeld Theorem 9.3, lines 75–84): imported via `Semigroup.isRegular_tfae` and its component
  implications in `PaperLib.GroupTheory.Semigroup.QuasiIdeal`.
- `main.tex` (`arXiv:2310.06728v1`), Section 4:
  - Lemma 4.1 (`\label{comp}`, lines 296–309): `fuzzyComp_fuzzyChar`,
    `fuzzyComp_fuzzySubsemigroupChar`.
  - Theorem 4.1 (`\label{osreg}`, lines 310–401):
    - `(i) ⇒ (ii)` (lines 320–336): `fuzzyRightIdeal_inf_leftIdeal_eq_comp_of_isRegular`.
    - `(ii) ⇒ (i)` (line 337): `isRegular_of_fuzzyRightIdeal_inf_leftIdeal_eq_comp`.
    - `(i) ⇒ (iii)` (lines 338–350): `fuzzyRightIdeal_leftIdeal_idem_and_quasi_of_isRegular`.
    - `(iii) ⇒ (i)` (line 351): `isRegular_of_fuzzyRightIdeal_leftIdeal_idem_and_quasi`.
    - `(i) ⇒ (iv)` (lines 352–398): `isFuzzyQuasiIdeal_fuzzyComp_of_isRegular`,
      `fuzzyQuasiIdeal_comp_full_comp_of_isRegular`, `fuzzyQuasiIdealSemigroup`,
      `fuzzyQuasiIdealSemigroup_mul_apply`, `isRegular_fuzzyQuasiIdeal`.
    - `(iv) ⇒ (i)` (lines 399–401): `isRegular_of_fuzzyQuasiIdeal_comp_full_comp`,
      `isRegular_of_fuzzyQuasiIdeal_regular`.
    - Combined four-way equivalence: `isRegular_fuzzy_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_06728

private lemma prod_infSemigroup_mul {S : Type*} [Semigroup S] (a b : S)
    (x y : unitInterval) :
    ((a, (⟨x⟩ : Semigroup.InfSemigroup unitInterval)) * (b, ⟨y⟩)) = (a * b, ⟨x ⊓ y⟩) :=
  Prod.ext rfl (Semigroup.InfSemigroup.ext (Semigroup.InfSemigroup.mul_val ⟨x⟩ ⟨y⟩))

/-! ### 1. Composition of Characteristic Fuzzy Subsets -/

section CharacteristicComposition

open scoped Pointwise

variable {S : Type*} [Semigroup S]

/-- The fuzzy composition $\chi_B \circ \chi_C$ takes value $1$ at $a \in S$ if and only if
$a \in B C$. -/
theorem fuzzyComp_fuzzyChar_apply_eq_one_iff (B C : Set S) (a : S) :
    fuzzyComp (fuzzyChar B) (fuzzyChar C) a = 1 ↔ a ∈ B * C := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · have hpos : (0 : unitInterval) < fuzzyComp (fuzzyChar B) (fuzzyChar C) a := by
      rw [h]
      exact zero_lt_one
    obtain ⟨s, t, hst, hlt⟩ := lt_fuzzyComp_iff.mp hpos
    have hs : s ∈ B := fuzzyChar_apply_pos_iff.mp (hlt.trans_le inf_le_left)
    have ht : t ∈ C := fuzzyChar_apply_pos_iff.mp (hlt.trans_le inf_le_right)
    exact hst ▸ Set.mul_mem_mul hs ht
  · rcases Set.mem_mul.mp ha with ⟨s, hs, t, ht, hst⟩
    refine le_antisymm unitInterval.le_one' ?_
    have hle := le_fuzzyComp_of_mul_eq (fuzzyChar B) (fuzzyChar C) hst
    rwa [fuzzyChar_apply_of_mem hs, fuzzyChar_apply_of_mem ht, inf_idem] at hle

/-- The fuzzy composition $\chi_B \circ \chi_C$ takes value $0$ at $a \in S$ if and only if
$a \notin B C$. -/
theorem fuzzyComp_fuzzyChar_apply_eq_zero_iff (B C : Set S) (a : S) :
    fuzzyComp (fuzzyChar B) (fuzzyChar C) a = 0 ↔ a ∉ B * C := by
  refine ⟨fun h ha ↦ ?_, fun ha ↦ ?_⟩
  · have h1 := (fuzzyComp_fuzzyChar_apply_eq_one_iff B C a).mpr ha
    rw [h] at h1
    exact zero_ne_one h1
  · refine le_antisymm (fuzzyComp_le_iff.mpr fun s t hst ↦ ?_) unitInterval.nonneg'
    by_cases hs : s ∈ B
    · have ht : t ∉ C := fun ht ↦ ha (hst ▸ Set.mul_mem_mul hs ht)
      rw [fuzzyChar_apply_of_notMem ht]
      exact inf_le_right
    · rw [fuzzyChar_apply_of_notMem hs]
      exact inf_le_left

/-- The fuzzy composition of the characteristic fuzzy subsets $\chi_B$ and $\chi_C$ equals the
characteristic fuzzy subset $\chi_{BC}$ of the pointwise set product $B C$. -/
theorem fuzzyComp_fuzzyChar (B C : Set S) :
    fuzzyComp (fuzzyChar B) (fuzzyChar C) = fuzzyChar (B * C) := by
  funext a
  by_cases ha : a ∈ B * C
  · rw [fuzzyChar_apply_of_mem ha]
    exact (fuzzyComp_fuzzyChar_apply_eq_one_iff B C a).mpr ha
  · rw [fuzzyChar_apply_of_notMem ha]
    exact (fuzzyComp_fuzzyChar_apply_eq_zero_iff B C a).mpr ha

/-- For subsemigroups $B, C \le S$, the fuzzy composition of their characteristic fuzzy
subsemigroups equals the characteristic fuzzy subset of the pointwise product $B C$. -/
theorem fuzzyComp_fuzzySubsemigroupChar (B C : Subsemigroup S) :
    fuzzyComp (fuzzySubsemigroupChar B) (fuzzySubsemigroupChar C) =
      fuzzyChar ((B : Set S) * (C : Set S)) := by
  rw [coe_fuzzySubsemigroupChar, coe_fuzzySubsemigroupChar, fuzzyComp_fuzzyChar]

end CharacteristicComposition

/-! ### 2. One-Sided Fuzzy Ideal Characterizations of Regularity -/

section OneSidedFuzzyRegularity

open scoped Pointwise

variable {S : Type*} [Semigroup S]

/-- For every fuzzy right ideal $f$ and fuzzy left ideal $g$ of a semigroup $S$,
$f \circ g \le f \wedge g$. -/
theorem fuzzyComp_le_inf_of_rightIdeal_leftIdeal (f : FuzzyRightIdeal S) (g : FuzzyLeftIdeal S) :
    fuzzyComp f g ≤ (f : S → unitInterval) ⊓ (g : S → unitInterval) := by
  intro a
  rw [Pi.inf_apply]
  refine fuzzyComp_le_iff.mpr fun b c hbc ↦ le_inf ?_ ?_
  · exact inf_le_left.trans (hbc ▸ f.le_mul_right b c)
  · exact inf_le_right.trans (hbc ▸ g.le_mul_left b c)

/-- In a regular semigroup $S$, every fuzzy right ideal $f$ and fuzzy left ideal $g$ satisfy
$f \wedge g = f \circ g$. -/
theorem fuzzyRightIdeal_inf_leftIdeal_eq_comp_of_isRegular (hS : Semigroup.IsRegular S)
    (f : FuzzyRightIdeal S) (g : FuzzyLeftIdeal S) :
    (f : S → unitInterval) ⊓ (g : S → unitInterval) = fuzzyComp f g := by
  have hSI : Semigroup.IsRegular (S × Semigroup.InfSemigroup unitInterval) :=
    hS.prod (Semigroup.InfSemigroup.isRegular unitInterval)
  let R : Set (S × Semigroup.InfSemigroup unitInterval) := psiRight f
  let L : Set (S × Semigroup.InfSemigroup unitInterval) := psiLeft g
  have hR : Semigroup.IsRightIdealSet R := by
    dsimp only [R]
    rw [AdmissibleRightIdeal.coe_eq_carrier]
    exact (psiRight f).isRightIdeal
  have hL : Semigroup.IsLeftIdealSet L := by
    dsimp only [L]
    rw [AdmissibleLeftIdeal.coe_eq_carrier]
    exact (psiLeft g).isLeftIdeal
  have hRL : R ∩ L = R * L := hSI.rightIdeal_inter_leftIdeal_eq_mul hR hL
  refine le_antisymm (fun a ↦ ?_) (fuzzyComp_le_inf_of_rightIdeal_leftIdeal f g)
  rw [Pi.inf_apply]
  have hmem : (a, (⟨f a ⊓ g a⟩ : Semigroup.InfSemigroup unitInterval)) ∈ R * L := by
    rw [← hRL]
    exact ⟨SetLike.mem_coe.mpr (mem_psiRight_iff.mpr inf_le_left),
      SetLike.mem_coe.mpr (mem_psiLeft_iff.mpr inf_le_right)⟩
  rcases Set.mem_mul.mp hmem with ⟨⟨b, ⟨x⟩⟩, hb, ⟨c, ⟨y⟩⟩, hc, hmul⟩
  have hxb : x ≤ f b := mem_psiRight_iff.mp (SetLike.mem_coe.mp hb)
  have hyc : y ≤ g c := mem_psiLeft_iff.mp (SetLike.mem_coe.mp hc)
  have hbc : b * c = a := congrArg Prod.fst hmul
  have hxy : x ⊓ y = f a ⊓ g a := by
    have hsnd := congrArg (fun p : S × Semigroup.InfSemigroup unitInterval ↦ p.2.val) hmul
    simpa [Prod.snd_mul, Semigroup.InfSemigroup.mul_val] using hsnd
  calc
    f a ⊓ g a = x ⊓ y := hxy.symm
    _ ≤ f b ⊓ g c := inf_le_inf hxb hyc
    _ ≤ fuzzyComp f g a := le_fuzzyComp_of_mul_eq f g hbc

/-- If $f \wedge g = f \circ g$ for every fuzzy right ideal $f$ and fuzzy left ideal $g$ of $S$,
then $S$ is regular. -/
theorem isRegular_of_fuzzyRightIdeal_inf_leftIdeal_eq_comp
    (h : ∀ (f : FuzzyRightIdeal S) (g : FuzzyLeftIdeal S),
      (f : S → unitInterval) ⊓ (g : S → unitInterval) = fuzzyComp f g) :
    Semigroup.IsRegular S := by
  refine ((Semigroup.isRegular_tfae S).out 2 1).mp fun R L hR hL ↦ ?_
  let f : FuzzyRightIdeal S :=
    ⟨fuzzyChar R, isFuzzyRightIdeal_iff.mp (isFuzzyRightIdeal_fuzzyChar_iff.mpr hR)⟩
  let g : FuzzyLeftIdeal S :=
    ⟨fuzzyChar L, isFuzzyLeftIdeal_iff.mp (isFuzzyLeftIdeal_fuzzyChar_iff.mpr hL)⟩
  have hfg := h f g
  rw [FuzzyRightIdeal.coe_mk, FuzzyLeftIdeal.coe_mk, ← fuzzyChar_inter,
    fuzzyComp_fuzzyChar] at hfg
  exact fuzzyChar_injective hfg

/-- In a regular semigroup $S$, every fuzzy right ideal $f$ and fuzzy left ideal $g$ satisfy
$f \circ f = f$, $g \circ g = g$, and $f \circ g$ is a fuzzy quasi-ideal. -/
theorem fuzzyRightIdeal_leftIdeal_idem_and_quasi_of_isRegular (hS : Semigroup.IsRegular S)
    (f : FuzzyRightIdeal S) (g : FuzzyLeftIdeal S) :
    fuzzyComp f f = f ∧ fuzzyComp g g = g ∧ IsFuzzyQuasiIdeal (fuzzyComp f g) := by
  have hSI : Semigroup.IsRegular (S × Semigroup.InfSemigroup unitInterval) :=
    hS.prod (Semigroup.InfSemigroup.isRegular unitInterval)
  refine ⟨?_, ?_, ?_⟩
  · let R : Set (S × Semigroup.InfSemigroup unitInterval) := psiRight f
    have hR : Semigroup.IsRightIdealSet R := by
      dsimp only [R]
      rw [AdmissibleRightIdeal.coe_eq_carrier]
      exact (psiRight f).isRightIdeal
    have hRR : R * R = R := hSI.rightIdeal_mul_self hR
    refine le_antisymm
      (fun a ↦ fuzzyComp_le_iff.mpr fun b c hbc ↦ inf_le_left.trans (hbc ▸ f.le_mul_right b c))
      (fun a ↦ ?_)
    have hmem : (a, (⟨f a⟩ : Semigroup.InfSemigroup unitInterval)) ∈ R * R := by
      rw [hRR]
      exact SetLike.mem_coe.mpr (mem_psiRight_iff.mpr le_rfl)
    rcases Set.mem_mul.mp hmem with ⟨⟨b, ⟨y⟩⟩, hb, ⟨c, ⟨z⟩⟩, hc, hmul⟩
    have hyb : y ≤ f b := mem_psiRight_iff.mp (SetLike.mem_coe.mp hb)
    have hzc : z ≤ f c := mem_psiRight_iff.mp (SetLike.mem_coe.mp hc)
    have hbc : b * c = a := congrArg Prod.fst hmul
    have hyz : y ⊓ z = f a := by
      have hsnd := congrArg (fun p : S × Semigroup.InfSemigroup unitInterval ↦ p.2.val) hmul
      simpa [Prod.snd_mul, Semigroup.InfSemigroup.mul_val] using hsnd
    calc
      f a = y ⊓ z := hyz.symm
      _ ≤ f b ⊓ f c := inf_le_inf hyb hzc
      _ ≤ fuzzyComp f f a := le_fuzzyComp_of_mul_eq f f hbc
  · let L : Set (S × Semigroup.InfSemigroup unitInterval) := psiLeft g
    have hL : Semigroup.IsLeftIdealSet L := by
      dsimp only [L]
      rw [AdmissibleLeftIdeal.coe_eq_carrier]
      exact (psiLeft g).isLeftIdeal
    have hLL : L * L = L := hSI.leftIdeal_mul_self hL
    refine le_antisymm
      (fun a ↦ fuzzyComp_le_iff.mpr fun b c hbc ↦ inf_le_right.trans (hbc ▸ g.le_mul_left b c))
      (fun a ↦ ?_)
    have hmem : (a, (⟨g a⟩ : Semigroup.InfSemigroup unitInterval)) ∈ L * L := by
      rw [hLL]
      exact SetLike.mem_coe.mpr (mem_psiLeft_iff.mpr le_rfl)
    rcases Set.mem_mul.mp hmem with ⟨⟨b, ⟨y⟩⟩, hb, ⟨c, ⟨z⟩⟩, hc, hmul⟩
    have hyb : y ≤ g b := mem_psiLeft_iff.mp (SetLike.mem_coe.mp hb)
    have hzc : z ≤ g c := mem_psiLeft_iff.mp (SetLike.mem_coe.mp hc)
    have hbc : b * c = a := congrArg Prod.fst hmul
    have hyz : y ⊓ z = g a := by
      have hsnd := congrArg (fun p : S × Semigroup.InfSemigroup unitInterval ↦ p.2.val) hmul
      simpa [Prod.snd_mul, Semigroup.InfSemigroup.mul_val] using hsnd
    calc
      g a = y ⊓ z := hyz.symm
      _ ≤ g b ⊓ g c := inf_le_inf hyb hzc
      _ ≤ fuzzyComp g g a := le_fuzzyComp_of_mul_eq g g hbc
  · rw [← fuzzyRightIdeal_inf_leftIdeal_eq_comp_of_isRegular hS f g]
    exact f.isFuzzyRightIdeal.inf_fuzzyLeftIdeal_isFuzzyQuasiIdeal g.isFuzzyLeftIdeal

/-- If every fuzzy right ideal $f$ and fuzzy left ideal $g$ of $S$ satisfy $f \circ f = f$,
$g \circ g = g$, and $f \circ g$ is a fuzzy quasi-ideal, then $S$ is regular. -/
theorem isRegular_of_fuzzyRightIdeal_leftIdeal_idem_and_quasi
    (h : ∀ (f : FuzzyRightIdeal S) (g : FuzzyLeftIdeal S),
      fuzzyComp f f = f ∧ fuzzyComp g g = g ∧ IsFuzzyQuasiIdeal (fuzzyComp f g)) :
    Semigroup.IsRegular S := by
  refine ((Semigroup.isRegular_tfae S).out 3 1).mp fun R L hR hL ↦ ?_
  let f : FuzzyRightIdeal S :=
    ⟨fuzzyChar R, isFuzzyRightIdeal_iff.mp (isFuzzyRightIdeal_fuzzyChar_iff.mpr hR)⟩
  let g : FuzzyLeftIdeal S :=
    ⟨fuzzyChar L, isFuzzyLeftIdeal_iff.mp (isFuzzyLeftIdeal_fuzzyChar_iff.mpr hL)⟩
  obtain ⟨hff, hgg, hfg⟩ := h f g
  rw [FuzzyRightIdeal.coe_mk, fuzzyComp_fuzzyChar] at hff
  rw [FuzzyLeftIdeal.coe_mk, fuzzyComp_fuzzyChar] at hgg
  rw [FuzzyRightIdeal.coe_mk, FuzzyLeftIdeal.coe_mk, fuzzyComp_fuzzyChar] at hfg
  exact ⟨fuzzyChar_injective hff, fuzzyChar_injective hgg,
    isFuzzyQuasiIdeal_fuzzyChar_iff.mp hfg⟩

end OneSidedFuzzyRegularity

/-! ### 3. Fuzzy Quasi-Ideal Semigroup of a Regular Semigroup -/

universe u

section FuzzyQuasiIdealRegularity

open scoped Pointwise

/-- In a regular semigroup $S$, the fuzzy composition $q_1 \circ q_2$ of any two fuzzy
quasi-ideals is again a fuzzy quasi-ideal. -/
theorem isFuzzyQuasiIdeal_fuzzyComp_of_isRegular {S : Type u} [Semigroup S]
    (hS : Semigroup.IsRegular S) (q₁ q₂ : FuzzyQuasiIdeal S) :
    IsFuzzyQuasiIdeal (fuzzyComp q₁ q₂) := by
  have hSI : Semigroup.IsRegular (S × Semigroup.InfSemigroup unitInterval) :=
    hS.prod (Semigroup.InfSemigroup.isRegular unitInterval)
  let Q₁ : Set (S × Semigroup.InfSemigroup unitInterval) := psiQuasi q₁
  let Q₂ : Set (S × Semigroup.InfSemigroup unitInterval) := psiQuasi q₂
  have hQ₁₂ : Semigroup.IsQuasiIdeal (Q₁ * Q₂) :=
    hSI.isQuasiIdeal_mul (psiQuasi q₁).isQuasiIdeal (psiQuasi q₂).isQuasiIdeal
  rw [isFuzzyQuasiIdeal_iff_forall]
  intro a
  rw [fuzzyComp_inf_fuzzyComp_le_iff]
  intro x₁ d₁ b₂ y₂ hx₁ hy₂
  simp only [fullFuzzy_apply, inf_eq_left.mpr unitInterval.le_one',
    inf_eq_right.mpr unitInterval.le_one']
  rw [fuzzyComp_def, fuzzyComp_def, iSup_inf_eq]
  refine iSup_le fun p ↦ ?_
  rw [inf_iSup_eq]
  refine iSup_le fun r ↦ ?_
  set b₁ : S := p.1.1
  set c₁ : S := p.1.2
  set c₂ : S := r.1.1
  set d₂ : S := r.1.2
  set v : unitInterval := (q₁ b₁ ⊓ q₂ c₁) ⊓ (q₁ c₂ ⊓ q₂ d₂)
  have hmemR : (a, (⟨v⟩ : Semigroup.InfSemigroup unitInterval)) ∈ (Q₁ * Q₂) * Set.univ := by
    have hprod : ((b₁, (⟨q₁ b₁⟩ : Semigroup.InfSemigroup unitInterval)) * (c₁, ⟨q₂ c₁⟩)) *
        (d₁, ⟨q₁ c₂ ⊓ q₂ d₂⟩) = (a, ⟨v⟩) := by
      rw [prod_infSemigroup_mul, prod_infSemigroup_mul, p.2, hx₁]
    rw [← hprod]
    exact Set.mul_mem_mul
      (Set.mul_mem_mul (SetLike.mem_coe.mpr (mem_psiQuasi_iff.mpr le_rfl))
        (SetLike.mem_coe.mpr (mem_psiQuasi_iff.mpr le_rfl)))
      (Set.mem_univ _)
  have hmemL : (a, (⟨v⟩ : Semigroup.InfSemigroup unitInterval)) ∈ Set.univ * (Q₁ * Q₂) := by
    have hprod : (b₂, (⟨q₁ b₁ ⊓ q₂ c₁⟩ : Semigroup.InfSemigroup unitInterval)) *
        ((c₂, ⟨q₁ c₂⟩) * (d₂, ⟨q₂ d₂⟩)) = (a, ⟨v⟩) := by
      rw [prod_infSemigroup_mul, prod_infSemigroup_mul, r.2, hy₂]
    rw [← hprod]
    exact Set.mul_mem_mul (Set.mem_univ _)
      (Set.mul_mem_mul (SetLike.mem_coe.mpr (mem_psiQuasi_iff.mpr le_rfl))
        (SetLike.mem_coe.mpr (mem_psiQuasi_iff.mpr le_rfl)))
  have hmem : (a, (⟨v⟩ : Semigroup.InfSemigroup unitInterval)) ∈ Q₁ * Q₂ :=
    Semigroup.isQuasiIdeal_iff.mp hQ₁₂ ⟨hmemR, hmemL⟩
  rcases Set.mem_mul.mp hmem with ⟨⟨s, ⟨x⟩⟩, hs, ⟨t, ⟨y⟩⟩, ht, hmul⟩
  have hxs : x ≤ q₁ s := mem_psiQuasi_iff.mp (SetLike.mem_coe.mp hs)
  have hyt : y ≤ q₂ t := mem_psiQuasi_iff.mp (SetLike.mem_coe.mp ht)
  have hst : s * t = a := congrArg Prod.fst hmul
  have hxy : x ⊓ y = v := by
    have hsnd := congrArg (fun u : S × Semigroup.InfSemigroup unitInterval ↦ u.2.val) hmul
    simpa [Prod.snd_mul, Semigroup.InfSemigroup.mul_val] using hsnd
  calc
    v = x ⊓ y := hxy.symm
    _ ≤ q₁ s ⊓ q₂ t := inf_le_inf hxs hyt
    _ ≤ fuzzyComp q₁ q₂ a := le_fuzzyComp_of_mul_eq q₁ q₂ hst

/-- In a regular semigroup $S$, every fuzzy quasi-ideal $q$ satisfies $q \circ S \circ q = q$. -/
theorem fuzzyQuasiIdeal_comp_full_comp_of_isRegular {S : Type u} [Semigroup S]
    (hS : Semigroup.IsRegular S) (q : FuzzyQuasiIdeal S) :
    fuzzyComp (fuzzyComp q (fullFuzzy S)) q = q := by
  have hSI : Semigroup.IsRegular (S × Semigroup.InfSemigroup unitInterval) :=
    hS.prod (Semigroup.InfSemigroup.isRegular unitInterval)
  let Q : Set (S × Semigroup.InfSemigroup unitInterval) := psiQuasi q
  have hQSQ : Q * Set.univ * Q = Q := hSI.quasiIdeal_mul_univ_mul (psiQuasi q).isQuasiIdeal
  refine le_antisymm q.isFuzzyQuasiIdeal.comp_fullFuzzy_comp_le fun a ↦ ?_
  have hmem : (a, (⟨q a⟩ : Semigroup.InfSemigroup unitInterval)) ∈ Q * Set.univ * Q := by
    rw [hQSQ]
    exact SetLike.mem_coe.mpr (mem_psiQuasi_iff.mpr le_rfl)
  rcases Set.mem_mul.mp hmem with ⟨p, hp, ⟨d, ⟨y⟩⟩, hd, hpd⟩
  rcases Set.mem_mul.mp hp with ⟨⟨b, ⟨x⟩⟩, hb, ⟨c, ⟨z⟩⟩, -, hbc⟩
  have hxb : x ≤ q b := mem_psiQuasi_iff.mp (SetLike.mem_coe.mp hb)
  have hyd : y ≤ q d := mem_psiQuasi_iff.mp (SetLike.mem_coe.mp hd)
  have hbcd : b * c * d = a := by
    have h1 : p.1 * d = a := congrArg Prod.fst hpd
    have h2 : b * c = p.1 := congrArg Prod.fst hbc
    rw [h2, h1]
  have hxzy : x ⊓ z ⊓ y = q a := by
    have h1 := congrArg (fun u : S × Semigroup.InfSemigroup unitInterval ↦ u.2.val) hpd
    have h2 := congrArg (fun u : S × Semigroup.InfSemigroup unitInterval ↦ u.2.val) hbc
    simp only [Prod.snd_mul, Semigroup.InfSemigroup.mul_val] at h1 h2
    rw [h2, h1]
  calc
    q a = x ⊓ z ⊓ y := hxzy.symm
    _ ≤ q b ⊓ fullFuzzy S c ⊓ q d :=
      inf_le_inf (inf_le_inf hxb (by rw [fullFuzzy_apply]; exact unitInterval.le_one')) hyd
    _ ≤ fuzzyComp (fuzzyComp q (fullFuzzy S)) q a :=
      le_fuzzyComp_three_of_mul_eq q (fullFuzzy S) q hbcd

/-- When $S$ is regular, the fuzzy quasi-ideals `FuzzyQuasiIdeal S` form a semigroup under fuzzy
composition $\circ$. -/
@[instance_reducible]
noncomputable def fuzzyQuasiIdealSemigroup {S : Type u} [Semigroup S]
    (hS : Semigroup.IsRegular S) : Semigroup (FuzzyQuasiIdeal S) where
  mul q₁ q₂ := ⟨fuzzyComp q₁ q₂, isFuzzyQuasiIdeal_fuzzyComp_of_isRegular hS q₁ q₂⟩
  mul_assoc q₁ q₂ q₃ := FuzzyQuasiIdeal.ext fun a ↦ congrFun (fuzzyComp_assoc q₁ q₂ q₃) a

/-- Underlying function of a product in `fuzzyQuasiIdealSemigroup`. -/
theorem fuzzyQuasiIdealSemigroup_mul_coe {S : Type u} [Semigroup S]
    (hS : Semigroup.IsRegular S) (q₁ q₂ : FuzzyQuasiIdeal S) :
    ((fuzzyQuasiIdealSemigroup hS).mul q₁ q₂ : S → unitInterval) = fuzzyComp q₁ q₂ := by
  rfl

/-- Evaluation of a product in `fuzzyQuasiIdealSemigroup` at an element of $S$. -/
@[simp] theorem fuzzyQuasiIdealSemigroup_mul_apply {S : Type u} [Semigroup S]
    (hS : Semigroup.IsRegular S) (q₁ q₂ : FuzzyQuasiIdeal S) (a : S) :
    (fuzzyQuasiIdealSemigroup hS).mul q₁ q₂ a = fuzzyComp q₁ q₂ a := by
  rfl

/-- When $S$ is regular, the semigroup `(FuzzyQuasiIdeal S, ∘)` of all fuzzy quasi-ideals of $S$
is itself regular, with `FuzzyQuasiIdeal.full S` as a common inner inverse. -/
theorem isRegular_fuzzyQuasiIdeal {S : Type u} [Semigroup S] (hS : Semigroup.IsRegular S) :
    @Semigroup.IsRegular (FuzzyQuasiIdeal S) (fuzzyQuasiIdealSemigroup hS) := by
  let _ : Semigroup (FuzzyQuasiIdeal S) := fuzzyQuasiIdealSemigroup hS
  intro q
  refine isVonNeumannRegularElem_iff.mpr
    ⟨FuzzyQuasiIdeal.full S, isInnerInverse_iff.mpr ?_⟩
  apply FuzzyQuasiIdeal.ext
  intro a
  change (fuzzyQuasiIdealSemigroup hS).mul
    ((fuzzyQuasiIdealSemigroup hS).mul q (FuzzyQuasiIdeal.full S)) q a = q a
  rw [fuzzyQuasiIdealSemigroup_mul_apply, fuzzyQuasiIdealSemigroup_mul_coe,
    FuzzyQuasiIdeal.coe_full]
  exact congrFun (fuzzyQuasiIdeal_comp_full_comp_of_isRegular hS q) a

/-- If every fuzzy quasi-ideal $q$ of $S$ satisfies $q \circ S \circ q = q$, then $S$ is regular.
-/
theorem isRegular_of_fuzzyQuasiIdeal_comp_full_comp {S : Type*} [Semigroup S]
    (h : ∀ q : FuzzyQuasiIdeal S, fuzzyComp (fuzzyComp q (fullFuzzy S)) q = q) :
    Semigroup.IsRegular S := by
  refine ((Semigroup.isRegular_tfae S).out 5 1).mp fun Q hQ ↦ ?_
  let q : FuzzyQuasiIdeal S := ⟨fuzzyChar Q, isFuzzyQuasiIdeal_fuzzyChar_iff.mpr hQ⟩
  have hq := h q
  rw [FuzzyQuasiIdeal.coe_mk, ← fuzzyChar_univ, fuzzyComp_fuzzyChar, fuzzyComp_fuzzyChar] at hq
  exact fuzzyChar_injective hq

/-- If every fuzzy quasi-ideal $q$ of $S$ admits a fuzzy quasi-ideal $r$ with $q \circ r \circ q =
q$, then $S$ is regular. -/
theorem isRegular_of_fuzzyQuasiIdeal_regular {S : Type*} [Semigroup S]
    (h : ∀ q : FuzzyQuasiIdeal S, ∃ r : FuzzyQuasiIdeal S, fuzzyComp (fuzzyComp q r) q = q) :
    Semigroup.IsRegular S := by
  refine isRegular_of_fuzzyQuasiIdeal_comp_full_comp fun q ↦ ?_
  obtain ⟨r, hr⟩ := h q
  refine le_antisymm q.isFuzzyQuasiIdeal.comp_fullFuzzy_comp_le ?_
  calc
    (q : S → unitInterval) = fuzzyComp (fuzzyComp q r) q := hr.symm
    _ ≤ fuzzyComp (fuzzyComp q (fullFuzzy S)) q :=
      fuzzyComp_mono (fuzzyComp_mono le_rfl (le_fullFuzzy r)) le_rfl

end FuzzyQuasiIdealRegularity

/-! ### 4. Main Four-Way Characterization of Regular Semigroups -/

/-- Fuzzy analogue of Steinfeld's regularity theorem: for any semigroup $S$, the following four
conditions are equivalent:
1. $S$ is regular;
2. $f \wedge g = f \circ g$ for every fuzzy right ideal $f$ and fuzzy left ideal $g$ of $S$;
3. $f \circ f = f$, $g \circ g = g$, and $f \circ g$ is a fuzzy quasi-ideal for every fuzzy right
   ideal $f$ and fuzzy left ideal $g$ of $S$;
4. the fuzzy quasi-ideals of $S$ are closed under $\circ$, form a regular semigroup under $\circ$,
   and satisfy $q \circ S \circ q = q$ for every fuzzy quasi-ideal $q$. -/
theorem isRegular_fuzzy_tfae (S : Type u) [Semigroup S] :
    List.TFAE [
      Semigroup.IsRegular S,
      ∀ (f : FuzzyRightIdeal S) (g : FuzzyLeftIdeal S),
        (f : S → unitInterval) ⊓ (g : S → unitInterval) = fuzzyComp f g,
      ∀ (f : FuzzyRightIdeal S) (g : FuzzyLeftIdeal S),
        fuzzyComp f f = f ∧ fuzzyComp g g = g ∧ IsFuzzyQuasiIdeal (fuzzyComp f g),
      (∀ q₁ q₂ : FuzzyQuasiIdeal S, IsFuzzyQuasiIdeal (fuzzyComp q₁ q₂)) ∧
        (∀ q : FuzzyQuasiIdeal S, ∃ r : FuzzyQuasiIdeal S,
          fuzzyComp (fuzzyComp q r) q = q) ∧
        (∀ q : FuzzyQuasiIdeal S, fuzzyComp (fuzzyComp q (fullFuzzy S)) q = q)
    ] := by
  tfae_have 1 → 2 := fuzzyRightIdeal_inf_leftIdeal_eq_comp_of_isRegular
  tfae_have 2 → 1 := isRegular_of_fuzzyRightIdeal_inf_leftIdeal_eq_comp
  tfae_have 1 → 3 := fuzzyRightIdeal_leftIdeal_idem_and_quasi_of_isRegular
  tfae_have 3 → 1 := isRegular_of_fuzzyRightIdeal_leftIdeal_idem_and_quasi
  tfae_have 1 → 4 := fun hS ↦
    ⟨isFuzzyQuasiIdeal_fuzzyComp_of_isRegular hS,
      fun q ↦ ⟨FuzzyQuasiIdeal.full S, by
        rw [FuzzyQuasiIdeal.coe_full]
        exact fuzzyQuasiIdeal_comp_full_comp_of_isRegular hS q⟩,
      fuzzyQuasiIdeal_comp_full_comp_of_isRegular hS⟩
  tfae_have 4 → 1 := fun h4 ↦ isRegular_of_fuzzyQuasiIdeal_comp_full_comp h4.2.2
  tfae_finish

/-! ### 5. Intended-Domain Non-Vacuity and Separation Witnesses -/

section Witnesses

open scoped Pointwise

/-- Positive intended-domain witness: on the non-abelian symmetric group `Equiv.Perm (Fin 3)`,
multiplication is non-commutative and all four equivalent conditions of `isRegular_fuzzy_tfae`
hold jointly. -/
theorem regular_fuzzy_tfae_perm_fin_three :
    (∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a) ∧
      Semigroup.IsRegular (Equiv.Perm (Fin 3)) ∧
      (∀ (f : FuzzyRightIdeal (Equiv.Perm (Fin 3))) (g : FuzzyLeftIdeal (Equiv.Perm (Fin 3))),
        (f : Equiv.Perm (Fin 3) → unitInterval) ⊓ (g : Equiv.Perm (Fin 3) → unitInterval) =
          fuzzyComp f g) ∧
      (∀ (f : FuzzyRightIdeal (Equiv.Perm (Fin 3))) (g : FuzzyLeftIdeal (Equiv.Perm (Fin 3))),
        fuzzyComp f f = f ∧ fuzzyComp g g = g ∧ IsFuzzyQuasiIdeal (fuzzyComp f g)) ∧
      ((∀ q₁ q₂ : FuzzyQuasiIdeal (Equiv.Perm (Fin 3)), IsFuzzyQuasiIdeal (fuzzyComp q₁ q₂)) ∧
        (∀ q : FuzzyQuasiIdeal (Equiv.Perm (Fin 3)), ∃ r : FuzzyQuasiIdeal (Equiv.Perm (Fin 3)),
          fuzzyComp (fuzzyComp q r) q = q) ∧
        (∀ q : FuzzyQuasiIdeal (Equiv.Perm (Fin 3)),
          fuzzyComp (fuzzyComp q (fullFuzzy (Equiv.Perm (Fin 3)))) q = q)) := by
  have hS : Semigroup.IsRegular (Equiv.Perm (Fin 3)) := Semigroup.isRegular_perm_fin_three
  have hTFAE := isRegular_fuzzy_tfae (Equiv.Perm (Fin 3))
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨⟨σ, τ, ?_⟩, hS,
    (hTFAE.out 1 2).mp hS, (hTFAE.out 1 3).mp hS, (hTFAE.out 1 4).mp hS⟩
  intro hEq
  have h0 : (σ * τ) 0 = (τ * σ) 0 := congrArg (fun π : Equiv.Perm (Fin 3) ↦ π 0) hEq
  revert h0
  decide

/-- Positive intended-domain witness: on the non-abelian rectangular band
`Semigroup.LeftZeroSemigroup Bool × Semigroup.RightZeroSemigroup Bool`, multiplication is
non-commutative and all four equivalent conditions of `isRegular_fuzzy_tfae` hold jointly. -/
theorem regular_fuzzy_tfae_rectBand_bool :
    let S := Semigroup.LeftZeroSemigroup Bool × Semigroup.RightZeroSemigroup Bool
    (∃ a b : S, a * b ≠ b * a) ∧
      Semigroup.IsRegular S ∧
      (∀ (f : FuzzyRightIdeal S) (g : FuzzyLeftIdeal S),
        (f : S → unitInterval) ⊓ (g : S → unitInterval) = fuzzyComp f g) ∧
      (∀ (f : FuzzyRightIdeal S) (g : FuzzyLeftIdeal S),
        fuzzyComp f f = f ∧ fuzzyComp g g = g ∧ IsFuzzyQuasiIdeal (fuzzyComp f g)) ∧
      ((∀ q₁ q₂ : FuzzyQuasiIdeal S, IsFuzzyQuasiIdeal (fuzzyComp q₁ q₂)) ∧
        (∀ q : FuzzyQuasiIdeal S, ∃ r : FuzzyQuasiIdeal S, fuzzyComp (fuzzyComp q r) q = q) ∧
        (∀ q : FuzzyQuasiIdeal S, fuzzyComp (fuzzyComp q (fullFuzzy S)) q = q)) := by
  let S := Semigroup.LeftZeroSemigroup Bool × Semigroup.RightZeroSemigroup Bool
  have hS : Semigroup.IsRegular S := Semigroup.isRegular_leftZero_prod_rightZero_bool
  have hTFAE := isRegular_fuzzy_tfae S
  let a : S := (⟨true⟩, ⟨true⟩)
  let b : S := (⟨false⟩, ⟨false⟩)
  refine ⟨⟨a, b, ?_⟩, hS,
    (hTFAE.out 1 2).mp hS, (hTFAE.out 1 3).mp hS, (hTFAE.out 1 4).mp hS⟩
  intro hEq
  have h1 : (a * b).1.val = (b * a).1.val := congrArg (fun p : S ↦ p.1.val) hEq
  change (a.1 * b.1).val = (b.1 * a.1).val at h1
  rw [Semigroup.LeftZeroSemigroup.mul_eq, Semigroup.LeftZeroSemigroup.mul_eq] at h1
  exact absurd h1 (by decide)

/-- Separation witness on the regular rectangular band: the characteristic function of the
singleton `{(⟨true⟩, ⟨true⟩)}` is a fuzzy quasi-ideal satisfying $q \circ S \circ q = q$ that is
neither a fuzzy left ideal nor a fuzzy right ideal. -/
theorem proper_fuzzyQuasiIdeal_rectBand_bool :
    let S := Semigroup.LeftZeroSemigroup Bool × Semigroup.RightZeroSemigroup Bool
    let q : S → unitInterval := fuzzyChar {(⟨true⟩, ⟨true⟩)}
    IsFuzzyQuasiIdeal q ∧ ¬ IsFuzzyLeftIdeal q ∧ ¬ IsFuzzyRightIdeal q ∧
      fuzzyComp (fuzzyComp q (fullFuzzy S)) q = q := by
  let S := Semigroup.LeftZeroSemigroup Bool × Semigroup.RightZeroSemigroup Bool
  obtain ⟨-, -, hQ, hnotL, hnotR, hQSQ⟩ := Semigroup.proper_quasiIdeal_rectBand_bool
  refine ⟨isFuzzyQuasiIdeal_fuzzyChar_iff.mpr hQ,
    fun hL ↦ hnotL (isFuzzyLeftIdeal_fuzzyChar_iff.mp hL),
    fun hR ↦ hnotR (isFuzzyRightIdeal_fuzzyChar_iff.mp hR), ?_⟩
  rw [← fuzzyChar_univ, fuzzyComp_fuzzyChar, fuzzyComp_fuzzyChar, hQSQ]

/-- Negative intended-domain witness: on the non-regular semigroup `Multiplicative ℕ`, all four
equivalent conditions of `isRegular_fuzzy_tfae` fail. -/
theorem not_regular_fuzzy_tfae_multiplicative_nat :
    ¬ Semigroup.IsRegular (Multiplicative ℕ) ∧
      ¬ (∀ (f : FuzzyRightIdeal (Multiplicative ℕ)) (g : FuzzyLeftIdeal (Multiplicative ℕ)),
        (f : Multiplicative ℕ → unitInterval) ⊓ (g : Multiplicative ℕ → unitInterval) =
          fuzzyComp f g) ∧
      ¬ (∀ (f : FuzzyRightIdeal (Multiplicative ℕ)) (g : FuzzyLeftIdeal (Multiplicative ℕ)),
        fuzzyComp f f = f ∧ fuzzyComp g g = g ∧ IsFuzzyQuasiIdeal (fuzzyComp f g)) ∧
      ¬ ((∀ q₁ q₂ : FuzzyQuasiIdeal (Multiplicative ℕ), IsFuzzyQuasiIdeal (fuzzyComp q₁ q₂)) ∧
        (∀ q : FuzzyQuasiIdeal (Multiplicative ℕ), ∃ r : FuzzyQuasiIdeal (Multiplicative ℕ),
          fuzzyComp (fuzzyComp q r) q = q) ∧
        (∀ q : FuzzyQuasiIdeal (Multiplicative ℕ),
          fuzzyComp (fuzzyComp q (fullFuzzy (Multiplicative ℕ))) q = q)) := by
  have hnot : ¬ Semigroup.IsRegular (Multiplicative ℕ) :=
    Semigroup.not_isRegular_multiplicative_nat
  have hTFAE := isRegular_fuzzy_tfae (Multiplicative ℕ)
  exact ⟨hnot, mt (hTFAE.out 2 1).mp hnot, mt (hTFAE.out 3 1).mp hnot,
    mt (hTFAE.out 4 1).mp hnot⟩

/-- Concrete failure witness on `Multiplicative ℕ`: the characteristic function of
`{x | 1 ≤ Multiplicative.toAdd x}` is a fuzzy quasi-ideal violating $q \circ S \circ q = q$. -/
theorem proper_fuzzyQuasiIdeal_multiplicative_nat_not_comp_full_comp :
    let q : Multiplicative ℕ → unitInterval := fuzzyChar {x | 1 ≤ Multiplicative.toAdd x}
    IsFuzzyQuasiIdeal q ∧ fuzzyComp (fuzzyComp q (fullFuzzy (Multiplicative ℕ))) q ≠ q := by
  obtain ⟨-, -, hQ, hneq⟩ := Semigroup.proper_quasiIdeal_multiplicative_nat_not_mul_univ_mul
  refine ⟨isFuzzyQuasiIdeal_fuzzyChar_iff.mpr hQ, fun hEq ↦ hneq ?_⟩
  rw [← fuzzyChar_univ, fuzzyComp_fuzzyChar, fuzzyComp_fuzzyChar] at hEq
  exact fuzzyChar_injective hEq

end Witnesses

end Papers.arxiv_2310_06728
