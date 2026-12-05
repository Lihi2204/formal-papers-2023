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

public import Papers.arxiv_2309_04280.FuzzyRoughLattice
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Concrete Lattice Examples for Fuzzy Rough Sets (`arXiv:2309.04280v1`, §7.6, §7.7 & Conclusions)

Formalization of Example 7.6 (`\label{ex:notfrs}`, `rough.tex:1771–1879`), Example 7.7
(`\label{ex:distlattice}`, `rough.tex:1881–1963`), and the non-distributivity example in the
Conclusions (`\label{ex:notdistr}`, `rough.tex:1994–2059`) of Gégény and Radeleczki
(`arXiv:2309.04280v1`):

1. **Example 7.6**: on $U = \{a, b, c\}$ (`Fin 3`) with $L = \{0, 0.1, 0.25,
   0.5, 0.75, 1\}$ and similarity relation $\theta$, verification of Table 2 for $f_1, f_2$,
   failure of the componentwise meet $(G, F) =
   (\underline{\theta}(f_1) \wedge \underline{\theta}(f_2), \overline{\theta}(f_1) \wedge
   \overline{\theta}(f_2))$ to belong to $\mathcal{FR}(U, \theta)$ or $\mathcal{FR}(U, L)$,
   characterization of the induced quasiorders $\varrho(G)$ and $R(F)$, and
   exact calculation of $\alpha_1 \wedge \alpha_2$ in $\mathcal{FR}(U, L)$ via construction `(5)`.
2. **Example 7.7**: on $U = \{a, b, c\}$ with $L = \{0, 0.5, 1\}$ and
   similarity relation $\theta$, exact enumeration of all 14 elements of the
   complete lattice $(\mathcal{FR}(U, L), \le)$, verification of its
   order structure, and proof that $(\mathcal{FR}(U, L), \le)$ is a distributive lattice.
3. **Conclusions Example**: verification that in the setting of
   Example 7.6 with $c = ((0.5, 0.5, 0.5), (0.5, 0.5, 0.5))$, one has
   $(\alpha_1 \wedge \alpha_2) \vee c = c \ne ((0.5, 0.5, 0.5), (0.75, 0.75, 0.5)) =
   (\alpha_1 \vee c) \wedge (\alpha_2 \vee c)$, refuting distributivity in general (and
   documenting the cross-reference swap `\ref{ex:distlattice}` vs `\ref{ex:notfrs}` in
   `rough.tex:1989, 1997, 1998, 2008`).

## Main declarations

- `Papers.arxiv_2309_04280.tenthUnitInterval`,
  `Papers.arxiv_2309_04280.nineTenthsUnitInterval`.
- `Papers.arxiv_2309_04280.exNotFrsRel`, `Papers.arxiv_2309_04280.exNotFrsSublattice`,
  `Papers.arxiv_2309_04280.isSimilarity_exNotFrsRel`,
  `Papers.arxiv_2309_04280.exNotFrsSet₁`, `Papers.arxiv_2309_04280.exNotFrsSet₂`,
  `Papers.arxiv_2309_04280.exNotFrs_upperApprox₁_eq`,
  `Papers.arxiv_2309_04280.exNotFrs_lowerApprox₁_eq`,
  `Papers.arxiv_2309_04280.exNotFrs_upperApprox₂_eq`,
  `Papers.arxiv_2309_04280.exNotFrs_lowerApprox₂_eq`,
  `Papers.arxiv_2309_04280.exNotFrs_componentwise_meet_not_mem`,
  `Papers.arxiv_2309_04280.lowerQuasiorder_exNotFrs_iff`,
  `Papers.arxiv_2309_04280.upperQuasiorder_exNotFrs_iff`,
  `Papers.arxiv_2309_04280.exNotFrs_meet_eq`.
- `Papers.arxiv_2309_04280.exDistLatticeRel`,
  `Papers.arxiv_2309_04280.exDistLatticeSublattice`,
  `Papers.arxiv_2309_04280.isSimilarity_exDistLatticeRel`,
  `Papers.arxiv_2309_04280.exDistLatticeCompleteLattice`,
  `Papers.arxiv_2309_04280.exDistLatticePair`,
  `Papers.arxiv_2309_04280.mem_lFuzzyRoughSets_exDistLattice_iff`,
  `Papers.arxiv_2309_04280.natCard_lFuzzyRoughSets_exDistLattice`,
  `Papers.arxiv_2309_04280.exDistLattice_distrib`.
- `Papers.arxiv_2309_04280.exNotDistr_c_mem`,
  `Papers.arxiv_2309_04280.exNotDistr_meet_lt_c`,
  `Papers.arxiv_2309_04280.exNotDistr_join₁_eq`,
  `Papers.arxiv_2309_04280.exNotDistr_join₂_eq`,
  `Papers.arxiv_2309_04280.exNotDistr_rhs_eq`,
  `Papers.arxiv_2309_04280.exNotDistr_not_distrib`.

## Source correspondence

- `rough.tex` (`arXiv:2309.04280v1`):
  - Lines 1771–1879 (`\label{ex:notfrs}`, Figures 3–4, Table 2): Example 7.6.
  - Lines 1881–1963 (`\label{ex:distlattice}`, Figures 5–6): Example 7.7.
  - Lines 1994–2059: Conclusions Example.

## Formalization Notes

- In the Conclusions (`rough.tex:1989, 1997, 1998, 2008`), `\ref{ex:distlattice}` and
  `\ref{ex:notfrs}` are swapped: Example 7.7 has
  $L = \{0, 0.5, 1\}$ and yields a 14-element distributive lattice (`exDistLattice_distrib`),
  whereas the non-distributivity computation in `\label{ex:notdistr}` (`rough.tex:1994–2059`)
  takes place over $L = \{0, 0.1, 0.25, 0.5, 0.75, 1\}$ and $\theta$ from Example 7.6. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_04280

open FuzzyRoughSet
open scoped unitInterval

section UnitConstantsAndFiniteSublattice

/-- The value $0.1 = 1/10 \in [0, 1]$. -/
noncomputable def tenthUnitInterval : I := ⟨1 / 10, by norm_num⟩

/-- Coercion of `tenthUnitInterval` to `ℝ`. -/
@[simp] lemma coe_tenthUnitInterval : (tenthUnitInterval : ℝ) = 1 / 10 := by rfl

/-- The value $0.9 = 9/10 \in [0, 1]$. -/
noncomputable def nineTenthsUnitInterval : I := ⟨9 / 10, by norm_num⟩

/-- Coercion of `nineTenthsUnitInterval` to `ℝ`. -/
@[simp] lemma coe_nineTenthsUnitInterval : (nineTenthsUnitInterval : ℝ) = 9 / 10 := by rfl

private noncomputable def completeSublatticeOfFinite {S : Set I} (hfin : S.Finite)
    (h0 : (0 : I) ∈ S) (h1 : (1 : I) ∈ S) : CompleteSublattice I :=
  CompleteSublattice.mk' S
    (fun s hs ↦ by
      by_cases hne : s.Nonempty
      · have hsf : s.Finite := hfin.subset hs
        have hmax : hsf.toFinset.max' (hsf.toFinset_nonempty.mpr hne) ∈ s :=
          hsf.mem_toFinset.mp (Finset.max'_mem _ _)
        have heq : sSup s = hsf.toFinset.max' (hsf.toFinset_nonempty.mpr hne) :=
          le_antisymm (sSup_le fun x hx ↦ Finset.le_max' _ x (hsf.mem_toFinset.mpr hx))
            (le_sSup hmax)
        exact heq ▸ hs hmax
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
        exact h0)
    (fun s hs ↦ by
      by_cases hne : s.Nonempty
      · have hsf : s.Finite := hfin.subset hs
        have hmin : hsf.toFinset.min' (hsf.toFinset_nonempty.mpr hne) ∈ s :=
          hsf.mem_toFinset.mp (Finset.min'_mem _ _)
        have heq : sInf s = hsf.toFinset.min' (hsf.toFinset_nonempty.mpr hne) :=
          le_antisymm (sInf_le hmin)
            (le_sInf fun x hx ↦ Finset.min'_le _ x (hsf.mem_toFinset.mpr hx))
        exact heq ▸ hs hmin
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty]
        exact h1)

private lemma coe_completeSublatticeOfFinite {S : Set I} (hfin : S.Finite)
    (h0 : (0 : I) ∈ S) (h1 : (1 : I) ∈ S) :
    (completeSublatticeOfFinite hfin h0 h1 : Set I) = S := by rfl

private lemma isGLB_pair_of_val_eq_inf {U : Type*} {L : CompleteSublattice I}
    {S : Set ((U → L) × (U → L))} (p q m : S)
    (hm : m.1 = (p.1.1 ⊓ q.1.1, p.1.2 ⊓ q.1.2)) : IsGLB {p, q} m := by
  refine ⟨?_, ?_⟩
  · rintro r (rfl | rfl)
    · exact Subtype.coe_le_coe.mp (hm ▸ Prod.mk_le_mk.mpr ⟨inf_le_left, inf_le_left⟩)
    · exact Subtype.coe_le_coe.mp (hm ▸ Prod.mk_le_mk.mpr ⟨inf_le_right, inf_le_right⟩)
  · intro r hr
    have hp : r.1 ≤ p.1 := hr (Or.inl rfl)
    have hq : r.1 ≤ q.1 := hr (Or.inr rfl)
    exact Subtype.coe_le_coe.mp (hm ▸ Prod.mk_le_mk.mpr ⟨le_inf hp.1 hq.1, le_inf hp.2 hq.2⟩)

private lemma isLUB_pair_of_val_eq_sup {U : Type*} {L : CompleteSublattice I}
    {S : Set ((U → L) × (U → L))} (p q j : S)
    (hj : j.1 = (p.1.1 ⊔ q.1.1, p.1.2 ⊔ q.1.2)) : IsLUB {p, q} j := by
  refine ⟨?_, ?_⟩
  · rintro r (rfl | rfl)
    · exact Subtype.coe_le_coe.mp (hj ▸ Prod.mk_le_mk.mpr ⟨le_sup_left, le_sup_left⟩)
    · exact Subtype.coe_le_coe.mp (hj ▸ Prod.mk_le_mk.mpr ⟨le_sup_right, le_sup_right⟩)
  · intro r hr
    have hp : p.1 ≤ r.1 := hr (Or.inl rfl)
    have hq : q.1 ≤ r.1 := hr (Or.inr rfl)
    exact Subtype.coe_le_coe.mp (hj ▸ Prod.mk_le_mk.mpr ⟨sup_le hp.1 hq.1, sup_le hp.2 hq.2⟩)

private lemma isGLB_pair_self {α : Type*} [SemilatticeInf α] (a b : α) :
    IsGLB {a, b} (a ⊓ b) :=
  ⟨by rintro _ (rfl | rfl) <;> [exact inf_le_left; exact inf_le_right],
    fun _ h ↦ le_inf (h (Or.inl rfl)) (h (Or.inr rfl))⟩

private lemma isLUB_pair_self {α : Type*} [SemilatticeSup α] (a b : α) :
    IsLUB {a, b} (a ⊔ b) :=
  ⟨by rintro _ (rfl | rfl) <;> [exact le_sup_left; exact le_sup_right],
    fun _ h ↦ sup_le (h (Or.inl rfl)) (h (Or.inr rfl))⟩

private lemma iInf_fin3 (g : Fin 3 → I) : (⨅ y : Fin 3, g y) = min (g 0) (min (g 1) (g 2)) :=
  le_antisymm (le_min (iInf_le _ 0) (le_min (iInf_le _ 1) (iInf_le _ 2)))
    (le_iInf fun y ↦ by fin_cases y <;> simp)

private lemma iSup_fin3 (g : Fin 3 → I) : (⨆ y : Fin 3, g y) = max (g 0) (max (g 1) (g 2)) :=
  le_antisymm (iSup_le fun y ↦ by fin_cases y <;> simp)
    (max_le (le_iSup _ 0) (max_le (le_iSup _ 1) (le_iSup _ 2)))

end UnitConstantsAndFiniteSublattice

section Example76AndConclusions

private noncomputable def val7 : Fin 7 → I :=
  ![0, tenthUnitInterval, quarterUnitInterval, halfUnitInterval,
    threeQuartersUnitInterval, nineTenthsUnitInterval, 1]

private lemma strictMono_val7 : StrictMono val7 := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i <;>
    · rw [← Subtype.coe_lt_coe]
      dsimp only [val7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
      norm_num [coe_tenthUnitInterval, coe_quarterUnitInterval, coe_halfUnitInterval,
        coe_threeQuartersUnitInterval, coe_nineTenthsUnitInterval]

private def symmIdx7 : Fin 7 → Fin 7
  | 0 => 6
  | 1 => 5
  | 2 => 4
  | 3 => 3
  | 4 => 2
  | 5 => 1
  | 6 => 0

private lemma symm_val7 (k : Fin 7) : σ (val7 k) = val7 (symmIdx7 k) := by
  fin_cases k <;>
    · apply Subtype.ext
      dsimp only [val7, symmIdx7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
      norm_num [unitInterval.coe_symm_eq, coe_tenthUnitInterval, coe_quarterUnitInterval,
        coe_halfUnitInterval, coe_threeQuartersUnitInterval, coe_nineTenthsUnitInterval]

private noncomputable def val6 : Fin 6 → I :=
  ![0, tenthUnitInterval, quarterUnitInterval, halfUnitInterval,
    threeQuartersUnitInterval, 1]

private def embed6To7 : Fin 6 → Fin 7
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6

private lemma val6_eq_val7 (k : Fin 6) : val6 k = val7 (embed6To7 k) := by
  fin_cases k <;> rfl

/-- The finite chain $L = \{0, 0.1, 0.25, 0.5, 0.75, 1\} \subseteq [0, 1]$ from Example 7.6
(`\label{ex:notfrs}`, `rough.tex:1774`). -/
noncomputable def exNotFrsSublattice : CompleteSublattice I :=
  completeSublatticeOfFinite (Set.finite_range val6) ⟨0, rfl⟩ ⟨5, rfl⟩

private lemma tenth_mem_exNotFrsSublattice : tenthUnitInterval ∈ exNotFrsSublattice := ⟨1, rfl⟩
private lemma half_mem_exNotFrsSublattice : halfUnitInterval ∈ exNotFrsSublattice := ⟨3, rfl⟩
private lemma threeQuarters_mem_exNotFrsSublattice :
    threeQuartersUnitInterval ∈ exNotFrsSublattice := ⟨4, rfl⟩
private lemma one_mem_exNotFrsSublattice : (1 : I) ∈ exNotFrsSublattice := ⟨5, rfl⟩

private lemma mem_exNotFrsSublattice_val7 {k : Fin 7} (hk : k ≠ 5) :
    val7 k ∈ exNotFrsSublattice := by
  fin_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact absurd rfl hk
  · exact ⟨5, rfl⟩

/-- The similarity relation $\theta$ on `Fin 3` ($0 = a, 1 = b, 2 = c$) from Example 7.6, Figure 3
(`\label{fig:theta4}`, `rough.tex:1776–1798`). -/
noncomputable def exNotFrsRel : Fin 3 → Fin 3 → I
  | 0, 0 | 1, 1 | 2, 2 => 1
  | 0, 1 | 1, 0 => threeQuartersUnitInterval
  | _, _ => quarterUnitInterval

private def relIdx76 : Fin 3 → Fin 3 → Fin 7
  | 0, 0 | 1, 1 | 2, 2 => 6
  | 0, 1 | 1, 0 => 4
  | _, _ => 2

private lemma exNotFrsRel_eq_val7 (x y : Fin 3) : exNotFrsRel x y = val7 (relIdx76 x y) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Figure 3 verification: `exNotFrsRel` is a fuzzy similarity relation. -/
theorem isSimilarity_exNotFrsRel : IsSimilarity exNotFrsRel := by
  rw [isSimilarity_iff, isTSimilarity_iff, isFuzzyReflexive_iff, isFuzzySymmetric_iff,
    isTTransitive_iff]
  have hrefl : ∀ x : Fin 3, relIdx76 x x = 6 := by decide
  have hsymm : ∀ x y : Fin 3, relIdx76 x y = relIdx76 y x := by decide
  have htrans : ∀ x y z : Fin 3, min (relIdx76 x y) (relIdx76 y z) ≤ relIdx76 x z := by decide
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [exNotFrsRel_eq_val7, hrefl x]; rfl
  · rw [exNotFrsRel_eq_val7, exNotFrsRel_eq_val7, hsymm x y]
  · rw [TNorm.godel_apply, exNotFrsRel_eq_val7, exNotFrsRel_eq_val7, exNotFrsRel_eq_val7,
      ← strictMono_val7.monotone.map_min, strictMono_val7.le_iff_le]
    exact htrans x y z

/-- Both $\theta(x, y)$ and $1 - \theta(x, y)$ belong to $L = \{0, 0.1, 0.25, 0.5, 0.75, 1\}$. -/
theorem exNotFrsRel_mem_and_neg_mem (x y : Fin 3) :
    exNotFrsRel x y ∈ exNotFrsSublattice ∧
      FuzzyNegation.standard (exNotFrsRel x y) ∈ exNotFrsSublattice := by
  fin_cases x <;> fin_cases y <;>
    · rw [exNotFrsRel_eq_val7, FuzzyNegation.standard_apply, symm_val7]
      exact ⟨mem_exNotFrsSublattice_val7 (by decide), mem_exNotFrsSublattice_val7 (by decide)⟩

/-- Complete-lattice instance on $\mathcal{FR}(U, L)$ in Example 7.6. -/
@[instance_reducible]
noncomputable def exNotFrsCompleteLattice :
    CompleteLattice (lFuzzyRoughSets TNorm.godel kleeneDienesImplication
      exNotFrsRel exNotFrsSublattice) := by
  have hex : ∀ S : Set (lFuzzyRoughSets TNorm.godel kleeneDienesImplication
      exNotFrsRel exNotFrsSublattice), ∃ m, IsGLB S m := fun S ↦ by
    classical
    let f : S → Fin 3 → exNotFrsSublattice := fun s ↦ (mem_lFuzzyRoughSets_iff.mp s.1.2).choose
    have hf_spec : ∀ s : S,
        coeLFuzzy s.1.1.1 = fuzzyLowerApprox kleeneDienesImplication exNotFrsRel (coeLFuzzy (f s)) ∧
        coeLFuzzy s.1.1.2 = fuzzyUpperApprox TNorm.godel exNotFrsRel (coeLFuzzy (f s)) :=
      fun s ↦ (mem_lFuzzyRoughSets_iff.mp s.1.2).choose_spec
    have hθfin : (Set.range (Function.uncurry exNotFrsRel)).Finite := Set.finite_range _
    rcases exists_isGLB_lFuzzyRoughSets_of_neg_rel_mem isConditionC_godel_kleeneDienes
      isSimilarity_exNotFrsRel (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).1)
      (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).2) hθfin
      (Set.finite_range _) (Set.finite_range _) (f := f) with ⟨f₀, _, _, _, hm⟩
    let g : S → lFuzzyRoughSets TNorm.godel kleeneDienesImplication
        exNotFrsRel exNotFrsSublattice :=
      fun s ↦ ⟨lFuzzyRoughSetOfNegMem isConditionC_godel_kleeneDienes
          (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).1)
          (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).2) (f s),
        lFuzzyRoughSetOfNegMem_mem_lFuzzyRoughSets _ _ _ (f s)⟩
    have hg : ∀ s : S, g s = s.1 := fun s ↦ Subtype.ext (Prod.ext
      (coeLFuzzy_injective ((coeLFuzzy_lFuzzyRoughSetOfNegMem_fst _ _ _ (f s)).trans
        (hf_spec s).1.symm))
      (coeLFuzzy_injective ((coeLFuzzy_lFuzzyRoughSetOfNegMem_snd _ _ _ (f s)).trans
        (hf_spec s).2.symm)))
    have hrange : Set.range g = S := by
      ext q
      exact ⟨by rintro ⟨s, rfl⟩; rw [hg s]; exact s.2, fun hq ↦ ⟨⟨q, hq⟩, hg ⟨q, hq⟩⟩⟩
    exact ⟨_, hrange ▸ hm⟩
  let _ : InfSet (lFuzzyRoughSets TNorm.godel kleeneDienesImplication
      exNotFrsRel exNotFrsSublattice) := ⟨fun S ↦ (hex S).choose⟩
  exact completeLatticeOfInf _ fun S ↦ (hex S).choose_spec

/-- The fuzzy set $f_1 = (1, 0.1, 0.5)$ from Example 7.6, Table 2. -/
noncomputable def exNotFrsSet₁ : Fin 3 → I :=
  ![1, tenthUnitInterval, halfUnitInterval]

/-- The fuzzy set $f_2 = (0.1, 1, 0.5)$ from Example 7.6, Table 2. -/
noncomputable def exNotFrsSet₂ : Fin 3 → I :=
  ![tenthUnitInterval, 1, halfUnitInterval]

private lemma upperApprox_exNotFrsRel_of_val7 {f : Fin 3 → I} {idx out : Fin 3 → Fin 7}
    (hf : ∀ x, f x = val7 (idx x))
    (hbound : ∀ x y : Fin 3, min (relIdx76 x y) (idx y) ≤ out x)
    (hattain : ∀ x : Fin 3, ∃ y : Fin 3, min (relIdx76 x y) (idx y) = out x) (x : Fin 3) :
    fuzzyUpperApprox TNorm.godel exNotFrsRel f x = val7 (out x) := by
  rw [fuzzyUpperApprox_apply]
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · rw [TNorm.godel_apply, exNotFrsRel_eq_val7, hf, ← strictMono_val7.monotone.map_min,
      strictMono_val7.le_iff_le]
    exact hbound x y
  · rcases hattain x with ⟨y, hy⟩
    refine le_iSup_of_le y ?_
    rw [TNorm.godel_apply, exNotFrsRel_eq_val7, hf, ← strictMono_val7.monotone.map_min, hy]

private lemma lowerApprox_exNotFrsRel_of_val7 {f : Fin 3 → I} {idx out : Fin 3 → Fin 7}
    (hf : ∀ x, f x = val7 (idx x))
    (hbound : ∀ x y : Fin 3, out x ≤ max (symmIdx7 (relIdx76 x y)) (idx y))
    (hattain : ∀ x : Fin 3, ∃ y : Fin 3, max (symmIdx7 (relIdx76 x y)) (idx y) = out x)
    (x : Fin 3) :
    fuzzyLowerApprox kleeneDienesImplication exNotFrsRel f x = val7 (out x) := by
  rw [fuzzyLowerApprox_apply]
  refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
  · rcases hattain x with ⟨y, hy⟩
    refine iInf_le_of_le y ?_
    rw [kleeneDienesImplication_apply, exNotFrsRel_eq_val7, symm_val7, hf,
      ← strictMono_val7.monotone.map_max, hy]
  · rw [kleeneDienesImplication_apply, exNotFrsRel_eq_val7, symm_val7, hf,
      ← strictMono_val7.monotone.map_max, strictMono_val7.le_iff_le]
    exact hbound x y

/-- Table 2 verification: $\overline{\theta}(f_1) = (1, 0.75, 0.5)$. -/
theorem exNotFrs_upperApprox₁_eq :
    fuzzyUpperApprox TNorm.godel exNotFrsRel exNotFrsSet₁ =
      ![1, threeQuartersUnitInterval, halfUnitInterval] := by
  funext x
  rw [upperApprox_exNotFrsRel_of_val7 (idx := ![6, 1, 3]) (out := ![6, 4, 3])
    (fun y ↦ by fin_cases y <;> rfl) (by decide) (by decide)]
  fin_cases x <;> rfl

/-- Table 2 verification: $\underline{\theta}(f_1) = (0.25, 0.1, 0.5)$. -/
theorem exNotFrs_lowerApprox₁_eq :
    fuzzyLowerApprox kleeneDienesImplication exNotFrsRel exNotFrsSet₁ =
      ![quarterUnitInterval, tenthUnitInterval, halfUnitInterval] := by
  funext x
  rw [lowerApprox_exNotFrsRel_of_val7 (idx := ![6, 1, 3]) (out := ![2, 1, 3])
    (fun y ↦ by fin_cases y <;> rfl) (by decide) (by decide)]
  fin_cases x <;> rfl

/-- Table 2 verification: $\overline{\theta}(f_2) = (0.75, 1, 0.5)$. -/
theorem exNotFrs_upperApprox₂_eq :
    fuzzyUpperApprox TNorm.godel exNotFrsRel exNotFrsSet₂ =
      ![threeQuartersUnitInterval, 1, halfUnitInterval] := by
  funext x
  rw [upperApprox_exNotFrsRel_of_val7 (idx := ![1, 6, 3]) (out := ![4, 6, 3])
    (fun y ↦ by fin_cases y <;> rfl) (by decide) (by decide)]
  fin_cases x <;> rfl

/-- Table 2 verification: $\underline{\theta}(f_2) = (0.1, 0.25, 0.5)$. -/
theorem exNotFrs_lowerApprox₂_eq :
    fuzzyLowerApprox kleeneDienesImplication exNotFrsRel exNotFrsSet₂ =
      ![tenthUnitInterval, quarterUnitInterval, halfUnitInterval] := by
  funext x
  rw [lowerApprox_exNotFrsRel_of_val7 (idx := ![1, 6, 3]) (out := ![1, 2, 3])
    (fun y ↦ by fin_cases y <;> rfl) (by decide) (by decide)]
  fin_cases x <;> rfl

/-- The componentwise meet $(G, F) = ((0.1, 0.1, 0.5), (0.75, 0.75, 0.5))$ in Example 7.6
(`rough.tex:1831–1839`) is not a fuzzy rough set. -/
theorem exNotFrs_componentwise_meet_not_mem :
    (fuzzyLowerApprox kleeneDienesImplication exNotFrsRel exNotFrsSet₁ ⊓
      fuzzyLowerApprox kleeneDienesImplication exNotFrsRel exNotFrsSet₂,
     fuzzyUpperApprox TNorm.godel exNotFrsRel exNotFrsSet₁ ⊓
      fuzzyUpperApprox TNorm.godel exNotFrsRel exNotFrsSet₂) ∉
      fuzzyRoughSets TNorm.godel kleeneDienesImplication exNotFrsRel := by
  rw [exNotFrs_lowerApprox₁_eq, exNotFrs_lowerApprox₂_eq,
    exNotFrs_upperApprox₁_eq, exNotFrs_upperApprox₂_eq, mem_fuzzyRoughSets_iff]
  rintro ⟨f, hf⟩
  rw [fuzzyRoughSetOf_def] at hf
  rcases Prod.mk.inj hf with ⟨hL, hU⟩
  have hL0 : fuzzyLowerApprox kleeneDienesImplication exNotFrsRel f 0 = tenthUnitInterval :=
    (congr_fun hL 0).trans (min_eq_right (strictMono_val7.monotone (by decide : (1 : Fin 7) ≤ 2)))
  have hL1 : fuzzyLowerApprox kleeneDienesImplication exNotFrsRel f 1 = tenthUnitInterval :=
    (congr_fun hL 1).trans (min_eq_left (strictMono_val7.monotone (by decide : (1 : Fin 7) ≤ 2)))
  have hU2 : fuzzyUpperApprox TNorm.godel exNotFrsRel f 2 = halfUnitInterval :=
    (congr_fun hU 2).trans (min_self halfUnitInterval)
  have hU0 : fuzzyUpperApprox TNorm.godel exNotFrsRel f 0 = threeQuartersUnitInterval :=
    (congr_fun hU 0).trans (min_eq_right (strictMono_val7.monotone (by decide : (4 : Fin 7) ≤ 6)))
  have hf0 : f 0 ≤ tenthUnitInterval := by
    rw [fuzzyLowerApprox_apply, iInf_fin3] at hL0
    have h00 : kleeneDienesImplication (exNotFrsRel 0 0) (f 0) = f 0 := by
      rw [kleeneDienesImplication_apply, exNotFrsRel_eq_val7, symm_val7]
      exact max_eq_right bot_le
    have h01 : quarterUnitInterval ≤ kleeneDienesImplication (exNotFrsRel 0 1) (f 1) := by
      rw [kleeneDienesImplication_apply, exNotFrsRel_eq_val7, symm_val7]
      exact le_max_left _ _
    have h02 : quarterUnitInterval ≤ kleeneDienesImplication (exNotFrsRel 0 2) (f 2) := by
      rw [kleeneDienesImplication_apply, exNotFrsRel_eq_val7, symm_val7]
      exact (strictMono_val7.monotone (by decide : (2 : Fin 7) ≤ 4)).trans (le_max_left _ _)
    rcases min_eq_iff.mp hL0 with ⟨h, _⟩ | ⟨h, _⟩
    · exact (h00.symm.trans h).le
    · exfalso
      exact (strictMono_val7 (by decide : (1 : Fin 7) < 2)).not_ge ((le_min h01 h02).trans_eq h)
  have hf1 : f 1 ≤ tenthUnitInterval := by
    rw [fuzzyLowerApprox_apply, iInf_fin3] at hL1
    have h10 : quarterUnitInterval ≤ kleeneDienesImplication (exNotFrsRel 1 0) (f 0) := by
      rw [kleeneDienesImplication_apply, exNotFrsRel_eq_val7, symm_val7]
      exact le_max_left _ _
    have h11 : kleeneDienesImplication (exNotFrsRel 1 1) (f 1) = f 1 := by
      rw [kleeneDienesImplication_apply, exNotFrsRel_eq_val7, symm_val7]
      exact max_eq_right bot_le
    have h12 : quarterUnitInterval ≤ kleeneDienesImplication (exNotFrsRel 1 2) (f 2) := by
      rw [kleeneDienesImplication_apply, exNotFrsRel_eq_val7, symm_val7]
      exact (strictMono_val7.monotone (by decide : (2 : Fin 7) ≤ 4)).trans (le_max_left _ _)
    rcases min_eq_iff.mp hL1 with ⟨h, _⟩ | ⟨h, _⟩
    · exfalso
      exact (strictMono_val7 (by decide : (1 : Fin 7) < 2)).not_ge (h10.trans_eq h)
    · rcases min_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact (h11.symm.trans h').le
      · exfalso
        exact (strictMono_val7 (by decide : (1 : Fin 7) < 2)).not_ge (h12.trans_eq h')
  have hf2 : f 2 ≤ halfUnitInterval := by
    have hle := self_le_fuzzyUpperApprox TNorm.godel
      (isTSimilarity_iff.mp (isSimilarity_exNotFrsRel.isTSimilarity TNorm.godel)).1 f 2
    rwa [hU2] at hle
  have hU0_le : fuzzyUpperApprox TNorm.godel exNotFrsRel f 0 ≤ halfUnitInterval := by
    rw [fuzzyUpperApprox_apply]
    refine iSup_le fun y ↦ ?_
    fin_cases y
    · exact (TNorm.godel.le_right _ _).trans hf0 |>.trans
        (strictMono_val7.monotone (by decide : (1 : Fin 7) ≤ 3))
    · exact (TNorm.godel.le_right _ _).trans hf1 |>.trans
        (strictMono_val7.monotone (by decide : (1 : Fin 7) ≤ 3))
    · exact (TNorm.godel.le_right _ _).trans hf2
  rw [hU0] at hU0_le
  exact (strictMono_val7 (by decide : (3 : Fin 7) < 4)).not_ge hU0_le

/-- The componentwise lower meet $G = \underline{\theta}(f_1) \wedge \underline{\theta}(f_2) =
(0.1, 0.1, 0.5)$ from Example 7.6 (`rough.tex:1831–1839`). -/
noncomputable def exNotFrsMeetG : Fin 3 → I :=
  ![tenthUnitInterval, tenthUnitInterval, halfUnitInterval]

/-- The componentwise upper meet $F = \overline{\theta}(f_1) \wedge \overline{\theta}(f_2) =
(0.75, 0.75, 0.5)$ from Example 7.6 (`rough.tex:1831–1839`). -/
noncomputable def exNotFrsMeetF : Fin 3 → I :=
  ![threeQuartersUnitInterval, threeQuartersUnitInterval, halfUnitInterval]

private lemma exNotFrsMeetG_fix :
    fuzzyLowerApprox kleeneDienesImplication exNotFrsRel exNotFrsMeetG = exNotFrsMeetG := by
  funext x
  rw [lowerApprox_exNotFrsRel_of_val7 (idx := ![1, 1, 3]) (out := ![1, 1, 3])
    (fun y ↦ by fin_cases y <;> rfl) (by decide) (by decide)]
  fin_cases x <;> rfl

private lemma exNotFrsMeetF_fix :
    fuzzyUpperApprox TNorm.godel exNotFrsRel exNotFrsMeetF = exNotFrsMeetF := by
  funext x
  rw [upperApprox_exNotFrsRel_of_val7 (idx := ![4, 4, 3]) (out := ![4, 4, 3])
    (fun y ↦ by fin_cases y <;> rfl) (by decide) (by decide)]
  fin_cases x <;> rfl

/-- Figure 4 verification: $\varrho(G)$ is the equality relation on `Fin 3`. -/
theorem lowerQuasiorder_exNotFrs_iff {x y : Fin 3} :
    lowerQuasiorder kleeneDienesImplication exNotFrsRel exNotFrsMeetG x y ↔ x = y := by
  rw [lowerQuasiorder_iff_ge_neg_of_conditionC isConditionC_godel_kleeneDienes
    isSimilarity_exNotFrsRel exNotFrsMeetG_fix, FuzzyNegation.standard_apply, exNotFrsRel_eq_val7,
    symm_val7]
  have hG : ∀ z : Fin 3, exNotFrsMeetG z = val7 ((![1, 1, 3] : Fin 3 → Fin 7) z) := by
    intro z; fin_cases z <;> rfl
  rw [hG, strictMono_val7.le_iff_le]
  revert x y; decide

/-- Figure 4 verification: $(x, y) \in R(F) \iff x = y \vee \{x, y\} \subseteq
\{0, 1\}$. -/
theorem upperQuasiorder_exNotFrs_iff {x y : Fin 3} :
    upperQuasiorder TNorm.godel exNotFrsRel exNotFrsMeetF x y ↔
      x = y ∨ (x ∈ ({0, 1} : Set (Fin 3)) ∧ y ∈ ({0, 1} : Set (Fin 3))) := by
  rw [upperQuasiorder_iff_le_of_conditionC isConditionC_godel_kleeneDienes
    isSimilarity_exNotFrsRel exNotFrsMeetF_fix, exNotFrsRel_eq_val7]
  have hF : ∀ z : Fin 3, exNotFrsMeetF z = val7 ((![4, 4, 3] : Fin 3 → Fin 7) z) := by
    intro z; fin_cases z <;> rfl
  rw [hF, strictMono_val7.le_iff_le]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x y; decide

/-- Figure 4 verification (`rough.tex:1874`): every singleton $\{x\}$ is a maximal $\varepsilon(G)$
class. -/
theorem isMaxLowerClass_exNotFrs_singleton (x : Fin 3) :
    IsMaxLowerClass kleeneDienesImplication exNotFrsRel exNotFrsMeetG {x} := by
  have hp := isPreorder_lowerQuasiorder_of_fix isConditionC_godel_kleeneDienes.isConditionID
    (isSimilarity_exNotFrsRel.isTQuasiorder TNorm.godel) exNotFrsMeetG_fix
  have hcl : lowerClass kleeneDienesImplication exNotFrsRel exNotFrsMeetG x = {x} := by
    ext y
    rw [mem_lowerClass_iff, lowerEquiv_iff, lowerQuasiorder_exNotFrs_iff,
      lowerQuasiorder_exNotFrs_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, h⟩⟩
  have hmem :
      ({x} : Set (Fin 3)) ∈ lowerClasses kleeneDienesImplication exNotFrsRel exNotFrsMeetG :=
    mem_lowerClasses_iff.mpr ⟨x, hcl⟩
  exact (isMaxLowerClass_iff_forall_notMem hp hmem).mpr fun a ha z hz hq ↦
    hz (Set.mem_singleton_iff.mpr ((lowerQuasiorder_exNotFrs_iff.mp hq).symm.trans
      (Set.mem_singleton_iff.mp ha)))

/-- Reference fuzzy set $f_0 = G = (0.1, 0.1, 0.5)$ from Example 7.6 (`rough.tex:1874–1878`). -/
noncomputable def exNotFrsMeetRef : Fin 3 → exNotFrsSublattice :=
  fun x ↦ ⟨exNotFrsMeetG x, by
    fin_cases x <;> first | exact tenth_mem_exNotFrsSublattice | exact half_mem_exNotFrsSublattice⟩

/-- Verification of `rough.tex:1874–1878`: $\overline{\theta}(f_0) = (0.25, 0.25, 0.5)$ and
$\underline{\theta}(f_0) = (0.1, 0.1, 0.5)$. -/
theorem exNotFrs_meetRef_approx_eq :
    fuzzyUpperApprox TNorm.godel exNotFrsRel (coeLFuzzy exNotFrsMeetRef) =
      ![quarterUnitInterval, quarterUnitInterval, halfUnitInterval] ∧
    fuzzyLowerApprox kleeneDienesImplication exNotFrsRel (coeLFuzzy exNotFrsMeetRef) =
      ![tenthUnitInterval, tenthUnitInterval, halfUnitInterval] := by
  refine ⟨?_, ?_⟩
  · funext x
    rw [upperApprox_exNotFrsRel_of_val7 (idx := ![1, 1, 3]) (out := ![2, 2, 3])
      (fun y ↦ by rw [coeLFuzzy_apply]; fin_cases y <;> rfl) (by decide) (by decide)]
    fin_cases x <;> rfl
  · funext x
    rw [lowerApprox_exNotFrsRel_of_val7 (idx := ![1, 1, 3]) (out := ![1, 1, 3])
      (fun y ↦ by rw [coeLFuzzy_apply]; fin_cases y <;> rfl) (by decide) (by decide)]
    fin_cases x <;> rfl

private lemma val7_le_of_le {i j : Fin 7} (h : i ≤ j) : val7 i ≤ val7 j :=
  strictMono_val7.monotone h

private noncomputable def exNotFrsSet₁L : Fin 3 → exNotFrsSublattice :=
  fun x ↦ ⟨exNotFrsSet₁ x, by
    fin_cases x <;>
      first
      | exact one_mem_exNotFrsSublattice
      | exact tenth_mem_exNotFrsSublattice
      | exact half_mem_exNotFrsSublattice⟩

private lemma coeLFuzzy_exNotFrsSet₁L : coeLFuzzy exNotFrsSet₁L = exNotFrsSet₁ :=
  funext fun x ↦ coeLFuzzy_apply exNotFrsSet₁L x

private noncomputable def exNotFrsSet₂L : Fin 3 → exNotFrsSublattice :=
  fun x ↦ ⟨exNotFrsSet₂ x, by
    fin_cases x <;>
      first
      | exact tenth_mem_exNotFrsSublattice
      | exact one_mem_exNotFrsSublattice
      | exact half_mem_exNotFrsSublattice⟩

private lemma coeLFuzzy_exNotFrsSet₂L : coeLFuzzy exNotFrsSet₂L = exNotFrsSet₂ :=
  funext fun x ↦ coeLFuzzy_apply exNotFrsSet₂L x

/-- $L$-valued fuzzy rough set $\alpha_1$ from Example 7.6 (`rough.tex:1821–1825`). -/
noncomputable def exNotFrsAlpha₁ :
    lFuzzyRoughSets TNorm.godel kleeneDienesImplication exNotFrsRel exNotFrsSublattice :=
  ⟨lFuzzyRoughSetOfNegMem isConditionC_godel_kleeneDienes
      (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).1)
      (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).2) exNotFrsSet₁L,
    lFuzzyRoughSetOfNegMem_mem_lFuzzyRoughSets _ _ _ _⟩

private lemma exNotFrsAlpha₁_fst_eq :
    coeLFuzzy exNotFrsAlpha₁.1.1 =
      ![quarterUnitInterval, tenthUnitInterval, halfUnitInterval] := by
  dsimp only [exNotFrsAlpha₁]
  rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_fst, coeLFuzzy_exNotFrsSet₁L, exNotFrs_lowerApprox₁_eq]

private lemma exNotFrsAlpha₁_snd_eq :
    coeLFuzzy exNotFrsAlpha₁.1.2 =
      ![1, threeQuartersUnitInterval, halfUnitInterval] := by
  dsimp only [exNotFrsAlpha₁]
  rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_snd, coeLFuzzy_exNotFrsSet₁L, exNotFrs_upperApprox₁_eq]

/-- $L$-valued fuzzy rough set $\alpha_2$ from Example 7.6 (`rough.tex:1826–1830`). -/
noncomputable def exNotFrsAlpha₂ :
    lFuzzyRoughSets TNorm.godel kleeneDienesImplication exNotFrsRel exNotFrsSublattice :=
  ⟨lFuzzyRoughSetOfNegMem isConditionC_godel_kleeneDienes
      (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).1)
      (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).2) exNotFrsSet₂L,
    lFuzzyRoughSetOfNegMem_mem_lFuzzyRoughSets _ _ _ _⟩

private lemma exNotFrsAlpha₂_fst_eq :
    coeLFuzzy exNotFrsAlpha₂.1.1 =
      ![tenthUnitInterval, quarterUnitInterval, halfUnitInterval] := by
  dsimp only [exNotFrsAlpha₂]
  rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_fst, coeLFuzzy_exNotFrsSet₂L, exNotFrs_lowerApprox₂_eq]

private lemma exNotFrsAlpha₂_snd_eq :
    coeLFuzzy exNotFrsAlpha₂.1.2 =
      ![threeQuartersUnitInterval, 1, halfUnitInterval] := by
  dsimp only [exNotFrsAlpha₂]
  rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_snd, coeLFuzzy_exNotFrsSet₂L, exNotFrs_upperApprox₂_eq]

/-- $L$-valued fuzzy rough set $\alpha_1 \wedge \alpha_2$ from Example 7.6 (`rough.tex:1874–1878`),
induced by $f_0 = (0.1, 0.1, 0.5)$. -/
noncomputable def exNotFrsMeetAlpha :
    lFuzzyRoughSets TNorm.godel kleeneDienesImplication exNotFrsRel exNotFrsSublattice :=
  ⟨lFuzzyRoughSetOfNegMem isConditionC_godel_kleeneDienes
      (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).1)
      (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).2) exNotFrsMeetRef,
    lFuzzyRoughSetOfNegMem_mem_lFuzzyRoughSets _ _ _ _⟩

/-- Example 7.6 (`\label{ex:notfrs}`, `rough.tex:1874–1878`): in $\mathcal{FR}(U, L)$,
$\alpha_1 \wedge \alpha_2$ equals $((0.1, 0.1, 0.5), (0.25, 0.25, 0.5))$. -/
theorem exNotFrs_meet_eq :
    let _ := exNotFrsCompleteLattice
    (exNotFrsAlpha₁ ⊓ exNotFrsAlpha₂ = exNotFrsMeetAlpha) ∧
      coeLFuzzy exNotFrsMeetAlpha.1.1 =
        ![tenthUnitInterval, tenthUnitInterval, halfUnitInterval] ∧
      coeLFuzzy exNotFrsMeetAlpha.1.2 =
        ![quarterUnitInterval, quarterUnitInterval, halfUnitInterval] := by
  let _ := exNotFrsCompleteLattice
  refine ⟨?_,
    (coeLFuzzy_lFuzzyRoughSetOfNegMem_fst _ _ _ _).trans exNotFrs_meetRef_approx_eq.2,
    (coeLFuzzy_lFuzzyRoughSetOfNegMem_snd _ _ _ _).trans exNotFrs_meetRef_approx_eq.1⟩
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · rcases mem_lFuzzyRoughSets_iff.mp (exNotFrsAlpha₁ ⊓ exNotFrsAlpha₂).2 with ⟨h, hhL, hhU⟩
    have hlow_le : fuzzyLowerApprox kleeneDienesImplication exNotFrsRel (coeLFuzzy h) ≤
        exNotFrsMeetG := by
      intro x
      have h1 : (exNotFrsAlpha₁ ⊓ exNotFrsAlpha₂).1.1 x ≤ exNotFrsAlpha₁.1.1 x :=
        (inf_le_left (a := exNotFrsAlpha₁) (b := exNotFrsAlpha₂)).1 x
      have h2 : (exNotFrsAlpha₁ ⊓ exNotFrsAlpha₂).1.1 x ≤ exNotFrsAlpha₂.1.1 x :=
        (inf_le_right (a := exNotFrsAlpha₁) (b := exNotFrsAlpha₂)).1 x
      have h1' : fuzzyLowerApprox kleeneDienesImplication exNotFrsRel (coeLFuzzy h) x ≤
          coeLFuzzy exNotFrsAlpha₁.1.1 x := by
        rw [← congr_fun hhL x, coeLFuzzy_apply, coeLFuzzy_apply]
        exact Subtype.coe_le_coe.mpr h1
      have h2' : fuzzyLowerApprox kleeneDienesImplication exNotFrsRel (coeLFuzzy h) x ≤
          coeLFuzzy exNotFrsAlpha₂.1.1 x := by
        rw [← congr_fun hhL x, coeLFuzzy_apply, coeLFuzzy_apply]
        exact Subtype.coe_le_coe.mpr h2
      rw [exNotFrsAlpha₁_fst_eq] at h1'
      rw [exNotFrsAlpha₂_fst_eq] at h2'
      fin_cases x
      · exact (le_min h1' h2').trans_eq
          (min_eq_right (val7_le_of_le (i := 1) (j := 2) (by decide)))
      · exact (le_min h1' h2').trans_eq
          (min_eq_left (val7_le_of_le (i := 1) (j := 2) (by decide)))
      · exact (le_min h1' h2').trans_eq (min_self _)
    have hh_le_G : coeLFuzzy h ≤ exNotFrsMeetG := fun x ↦ by
      have heq := fuzzyLowerApprox_apply_eq_of_isMaxLowerClass_singleton_of_fix
        isConditionC_godel_kleeneDienes isSimilarity_exNotFrsRel (Set.finite_range _)
        exNotFrsMeetG_fix (isMaxLowerClass_exNotFrs_singleton x) (hlow_le x)
      exact heq.symm.trans_le (hlow_le x)
    have hh_le_ref : coeLFuzzy h ≤ coeLFuzzy exNotFrsMeetRef :=
      fun x ↦ (hh_le_G x).trans_eq (coeLFuzzy_apply exNotFrsMeetRef x).symm
    refine Subtype.coe_le_coe.mp (Prod.mk_le_mk.mpr ⟨coeLFuzzy_le_coeLFuzzy.mp ?_,
      coeLFuzzy_le_coeLFuzzy.mp ?_⟩)
    · rw [hhL, coeLFuzzy_lFuzzyRoughSetOfNegMem_fst]
      exact hlow_le.trans_eq exNotFrs_meetRef_approx_eq.2.symm
    · rw [hhU, coeLFuzzy_lFuzzyRoughSetOfNegMem_snd]
      exact fuzzyUpperApprox_mono TNorm.godel.mono_right exNotFrsRel hh_le_ref
  · refine Subtype.coe_le_coe.mp (Prod.mk_le_mk.mpr ⟨coeLFuzzy_le_coeLFuzzy.mp ?_,
      coeLFuzzy_le_coeLFuzzy.mp ?_⟩)
    · change coeLFuzzy exNotFrsMeetAlpha.1.1 ≤ coeLFuzzy exNotFrsAlpha₁.1.1
      dsimp only [exNotFrsMeetAlpha]
      rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_fst, exNotFrs_meetRef_approx_eq.2,
        exNotFrsAlpha₁_fst_eq]
      intro x; fin_cases x
      · exact val7_le_of_le (i := 1) (j := 2) (by decide)
      · exact le_rfl
      · exact le_rfl
    · change coeLFuzzy exNotFrsMeetAlpha.1.2 ≤ coeLFuzzy exNotFrsAlpha₁.1.2
      dsimp only [exNotFrsMeetAlpha]
      rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_snd, exNotFrs_meetRef_approx_eq.1,
        exNotFrsAlpha₁_snd_eq]
      intro x; fin_cases x
      · exact val7_le_of_le (i := 2) (j := 6) (by decide)
      · exact val7_le_of_le (i := 2) (j := 4) (by decide)
      · exact le_rfl
  · refine Subtype.coe_le_coe.mp (Prod.mk_le_mk.mpr ⟨coeLFuzzy_le_coeLFuzzy.mp ?_,
      coeLFuzzy_le_coeLFuzzy.mp ?_⟩)
    · change coeLFuzzy exNotFrsMeetAlpha.1.1 ≤ coeLFuzzy exNotFrsAlpha₂.1.1
      dsimp only [exNotFrsMeetAlpha]
      rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_fst, exNotFrs_meetRef_approx_eq.2,
        exNotFrsAlpha₂_fst_eq]
      intro x; fin_cases x
      · exact le_rfl
      · exact val7_le_of_le (i := 1) (j := 2) (by decide)
      · exact le_rfl
    · change coeLFuzzy exNotFrsMeetAlpha.1.2 ≤ coeLFuzzy exNotFrsAlpha₂.1.2
      dsimp only [exNotFrsMeetAlpha]
      rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_snd, exNotFrs_meetRef_approx_eq.1,
        exNotFrsAlpha₂_snd_eq]
      intro x; fin_cases x
      · exact val7_le_of_le (i := 2) (j := 4) (by decide)
      · exact val7_le_of_le (i := 2) (j := 6) (by decide)
      · exact le_rfl

/-- The fuzzy rough set $c = ((0.5, 0.5, 0.5), (0.5, 0.5, 0.5))$ from Conclusions Example
(`\label{ex:notdistr}`, `rough.tex:1998–2002`), induced by $h_c = (0.5, 0.5, 0.5)$. -/
noncomputable def exNotDistrC :
    lFuzzyRoughSets TNorm.godel kleeneDienesImplication exNotFrsRel exNotFrsSublattice :=
  ⟨lFuzzyRoughSetOfNegMem isConditionC_godel_kleeneDienes
      (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).1)
      (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).2)
      (fun _ ↦ ⟨halfUnitInterval, half_mem_exNotFrsSublattice⟩),
    lFuzzyRoughSetOfNegMem_mem_lFuzzyRoughSets _ _ _ _⟩

/-- Verification that $c = ((0.5, 0.5, 0.5), (0.5, 0.5, 0.5))$ is induced by $h_c = (0.5, 0.5, 0.5)$
(`rough.tex:1998–2002`). -/
theorem exNotDistr_c_mem :
    coeLFuzzy exNotDistrC.1.1 = ![halfUnitInterval, halfUnitInterval, halfUnitInterval] ∧
      coeLFuzzy exNotDistrC.1.2 = ![halfUnitInterval, halfUnitInterval, halfUnitInterval] := by
  refine ⟨?_, ?_⟩
  · dsimp only [exNotDistrC]
    rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_fst]
    funext x
    rw [lowerApprox_exNotFrsRel_of_val7 (idx := ![3, 3, 3]) (out := ![3, 3, 3])
      (fun y ↦ by rw [coeLFuzzy_apply]; fin_cases y <;> rfl) (by decide) (by decide)]
    fin_cases x <;> rfl
  · dsimp only [exNotDistrC]
    rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_snd]
    funext x
    rw [upperApprox_exNotFrsRel_of_val7 (idx := ![3, 3, 3]) (out := ![3, 3, 3])
      (fun y ↦ by rw [coeLFuzzy_apply]; fin_cases y <;> rfl) (by decide) (by decide)]
    fin_cases x <;> rfl

/-- Verification of `rough.tex:2008–2013`: $\alpha_1 \wedge \alpha_2 < c$, hence
$(\alpha_1 \wedge \alpha_2) \vee c = c$. -/
theorem exNotDistr_meet_lt_c :
    let _ := exNotFrsCompleteLattice
    exNotFrsAlpha₁ ⊓ exNotFrsAlpha₂ < exNotDistrC ∧
      (exNotFrsAlpha₁ ⊓ exNotFrsAlpha₂) ⊔ exNotDistrC = exNotDistrC := by
  let _ := exNotFrsCompleteLattice
  have hle : exNotFrsAlpha₁ ⊓ exNotFrsAlpha₂ ≤ exNotDistrC := by
    rw [exNotFrs_meet_eq.1]
    refine Subtype.coe_le_coe.mp (Prod.mk_le_mk.mpr ⟨coeLFuzzy_le_coeLFuzzy.mp ?_,
      coeLFuzzy_le_coeLFuzzy.mp ?_⟩)
    · change coeLFuzzy exNotFrsMeetAlpha.1.1 ≤ coeLFuzzy exNotDistrC.1.1
      rw [exNotFrs_meet_eq.2.1, exNotDistr_c_mem.1]
      intro x; fin_cases x
      · exact val7_le_of_le (i := 1) (j := 3) (by decide)
      · exact val7_le_of_le (i := 1) (j := 3) (by decide)
      · exact le_rfl
    · change coeLFuzzy exNotFrsMeetAlpha.1.2 ≤ coeLFuzzy exNotDistrC.1.2
      rw [exNotFrs_meet_eq.2.2, exNotDistr_c_mem.2]
      intro x; fin_cases x
      · exact val7_le_of_le (i := 2) (j := 3) (by decide)
      · exact val7_le_of_le (i := 2) (j := 3) (by decide)
      · exact le_rfl
  have hne : exNotFrsAlpha₁ ⊓ exNotFrsAlpha₂ ≠ exNotDistrC := by
    intro heq
    have h0 := congr_fun (congr_arg coeLFuzzy (congr_arg Prod.fst (congr_arg Subtype.val heq))) 0
    rw [exNotFrs_meet_eq.1, exNotFrs_meet_eq.2.1, exNotDistr_c_mem.1] at h0
    exact (strictMono_val7 (by decide : (1 : Fin 7) < 3)).ne h0
  exact ⟨lt_of_le_of_ne hle hne, sup_of_le_right hle⟩

/-- Verification of `rough.tex:2016–2037` for $\alpha_1 \vee c$: it is induced by
$h_1 = (1, 0.5, 0.5)$ and equals $((0.5, 0.5, 0.5), (1, 0.75, 0.5))$. -/
theorem exNotDistr_join₁_eq :
    let _ := exNotFrsCompleteLattice
    coeLFuzzy (exNotFrsAlpha₁ ⊔ exNotDistrC).1.1 =
        ![halfUnitInterval, halfUnitInterval, halfUnitInterval] ∧
      coeLFuzzy (exNotFrsAlpha₁ ⊔ exNotDistrC).1.2 =
        ![1, threeQuartersUnitInterval, halfUnitInterval] := by
  let _ := exNotFrsCompleteLattice
  let h₁ : Fin 3 → exNotFrsSublattice :=
    fun x ↦ ⟨(![1, halfUnitInterval, halfUnitInterval] : Fin 3 → I) x, by
      fin_cases x <;> first | exact one_mem_exNotFrsSublattice | exact half_mem_exNotFrsSublattice⟩
  let j₁ : lFuzzyRoughSets TNorm.godel kleeneDienesImplication exNotFrsRel exNotFrsSublattice :=
    ⟨lFuzzyRoughSetOfNegMem isConditionC_godel_kleeneDienes
        (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).1)
        (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).2) h₁,
      lFuzzyRoughSetOfNegMem_mem_lFuzzyRoughSets _ _ _ _⟩
  have hh₁ : ∀ y : Fin 3, coeLFuzzy h₁ y = val7 ((![6, 3, 3] : Fin 3 → Fin 7) y) := by
    intro y; rw [coeLFuzzy_apply]; dsimp only [h₁]; fin_cases y <;> rfl
  have hj₁L : coeLFuzzy j₁.1.1 = ![halfUnitInterval, halfUnitInterval, halfUnitInterval] := by
    rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_fst]
    funext x
    rw [lowerApprox_exNotFrsRel_of_val7 (out := ![3, 3, 3]) hh₁ (by decide) (by decide)]
    fin_cases x <;> rfl
  have hj₁U : coeLFuzzy j₁.1.2 = ![1, threeQuartersUnitInterval, halfUnitInterval] := by
    rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_snd]
    funext x
    rw [upperApprox_exNotFrsRel_of_val7 (out := ![6, 4, 3]) hh₁ (by decide) (by decide)]
    fin_cases x <;> rfl
  have hsup : exNotFrsAlpha₁ ⊔ exNotDistrC = j₁ := by
    refine ((isLUB_pair_of_val_eq_sup exNotFrsAlpha₁ exNotDistrC j₁ (Prod.ext
      (coeLFuzzy_injective ?_) (coeLFuzzy_injective ?_))).unique
      (isLUB_pair_self exNotFrsAlpha₁ exNotDistrC)).symm
    · rw [hj₁L]; funext x
      rw [coeLFuzzy_apply]
      change _ = max (exNotFrsAlpha₁.1.1 x : I) (exNotDistrC.1.1 x : I)
      rw [← coeLFuzzy_apply, ← coeLFuzzy_apply, exNotFrsAlpha₁_fst_eq, exNotDistr_c_mem.1]
      fin_cases x
      · exact (max_eq_right (val7_le_of_le (i := 2) (j := 3) (by decide))).symm
      · exact (max_eq_right (val7_le_of_le (i := 1) (j := 3) (by decide))).symm
      · exact (max_self _).symm
    · rw [hj₁U]; funext x
      rw [coeLFuzzy_apply]
      change _ = max (exNotFrsAlpha₁.1.2 x : I) (exNotDistrC.1.2 x : I)
      rw [← coeLFuzzy_apply, ← coeLFuzzy_apply, exNotFrsAlpha₁_snd_eq, exNotDistr_c_mem.2]
      fin_cases x
      · exact (max_eq_left (val7_le_of_le (i := 3) (j := 6) (by decide))).symm
      · exact (max_eq_left (val7_le_of_le (i := 3) (j := 4) (by decide))).symm
      · exact (max_self _).symm
  exact ⟨hsup ▸ hj₁L, hsup ▸ hj₁U⟩

/-- Verification of `rough.tex:2021–2037` for $\alpha_2 \vee c$: it is induced by
$h_2 = (0.5, 1, 0.5)$ and equals $((0.5, 0.5, 0.5), (0.75, 1, 0.5))$. -/
theorem exNotDistr_join₂_eq :
    let _ := exNotFrsCompleteLattice
    coeLFuzzy (exNotFrsAlpha₂ ⊔ exNotDistrC).1.1 =
        ![halfUnitInterval, halfUnitInterval, halfUnitInterval] ∧
      coeLFuzzy (exNotFrsAlpha₂ ⊔ exNotDistrC).1.2 =
        ![threeQuartersUnitInterval, 1, halfUnitInterval] := by
  let _ := exNotFrsCompleteLattice
  let h₂ : Fin 3 → exNotFrsSublattice :=
    fun x ↦ ⟨(![halfUnitInterval, 1, halfUnitInterval] : Fin 3 → I) x, by
      fin_cases x <;> first | exact half_mem_exNotFrsSublattice | exact one_mem_exNotFrsSublattice⟩
  let j₂ : lFuzzyRoughSets TNorm.godel kleeneDienesImplication exNotFrsRel exNotFrsSublattice :=
    ⟨lFuzzyRoughSetOfNegMem isConditionC_godel_kleeneDienes
        (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).1)
        (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).2) h₂,
      lFuzzyRoughSetOfNegMem_mem_lFuzzyRoughSets _ _ _ _⟩
  have hh₂ : ∀ y : Fin 3, coeLFuzzy h₂ y = val7 ((![3, 6, 3] : Fin 3 → Fin 7) y) := by
    intro y; rw [coeLFuzzy_apply]; dsimp only [h₂]; fin_cases y <;> rfl
  have hj₂L : coeLFuzzy j₂.1.1 = ![halfUnitInterval, halfUnitInterval, halfUnitInterval] := by
    rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_fst]
    funext x
    rw [lowerApprox_exNotFrsRel_of_val7 (out := ![3, 3, 3]) hh₂ (by decide) (by decide)]
    fin_cases x <;> rfl
  have hj₂U : coeLFuzzy j₂.1.2 = ![threeQuartersUnitInterval, 1, halfUnitInterval] := by
    rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_snd]
    funext x
    rw [upperApprox_exNotFrsRel_of_val7 (out := ![4, 6, 3]) hh₂ (by decide) (by decide)]
    fin_cases x <;> rfl
  have hsup : exNotFrsAlpha₂ ⊔ exNotDistrC = j₂ := by
    refine ((isLUB_pair_of_val_eq_sup exNotFrsAlpha₂ exNotDistrC j₂ (Prod.ext
      (coeLFuzzy_injective ?_) (coeLFuzzy_injective ?_))).unique
      (isLUB_pair_self exNotFrsAlpha₂ exNotDistrC)).symm
    · rw [hj₂L]; funext x
      rw [coeLFuzzy_apply]
      change _ = max (exNotFrsAlpha₂.1.1 x : I) (exNotDistrC.1.1 x : I)
      rw [← coeLFuzzy_apply, ← coeLFuzzy_apply, exNotFrsAlpha₂_fst_eq, exNotDistr_c_mem.1]
      fin_cases x
      · exact (max_eq_right (val7_le_of_le (i := 1) (j := 3) (by decide))).symm
      · exact (max_eq_right (val7_le_of_le (i := 2) (j := 3) (by decide))).symm
      · exact (max_self _).symm
    · rw [hj₂U]; funext x
      rw [coeLFuzzy_apply]
      change _ = max (exNotFrsAlpha₂.1.2 x : I) (exNotDistrC.1.2 x : I)
      rw [← coeLFuzzy_apply, ← coeLFuzzy_apply, exNotFrsAlpha₂_snd_eq, exNotDistr_c_mem.2]
      fin_cases x
      · exact (max_eq_left (val7_le_of_le (i := 3) (j := 4) (by decide))).symm
      · exact (max_eq_left (val7_le_of_le (i := 3) (j := 6) (by decide))).symm
      · exact (max_self _).symm
  exact ⟨hsup ▸ hj₂L, hsup ▸ hj₂U⟩

/-- Verification of `rough.tex:2041–2058` for $(\alpha_1 \vee c) \wedge (\alpha_2 \vee c)$: it is
induced by $m = (0.75, 0.5, 0.5)$ and equals $((0.5, 0.5, 0.5), (0.75, 0.75, 0.5))$. -/
theorem exNotDistr_rhs_eq :
    let _ := exNotFrsCompleteLattice
    coeLFuzzy ((exNotFrsAlpha₁ ⊔ exNotDistrC) ⊓ (exNotFrsAlpha₂ ⊔ exNotDistrC)).1.1 =
        ![halfUnitInterval, halfUnitInterval, halfUnitInterval] ∧
      coeLFuzzy ((exNotFrsAlpha₁ ⊔ exNotDistrC) ⊓ (exNotFrsAlpha₂ ⊔ exNotDistrC)).1.2 =
        ![threeQuartersUnitInterval, threeQuartersUnitInterval, halfUnitInterval] := by
  let _ := exNotFrsCompleteLattice
  let mRef : Fin 3 → exNotFrsSublattice :=
    fun x ↦ ⟨(![threeQuartersUnitInterval, halfUnitInterval, halfUnitInterval] : Fin 3 → I) x, by
      fin_cases x <;>
        first | exact threeQuarters_mem_exNotFrsSublattice | exact half_mem_exNotFrsSublattice⟩
  let m : lFuzzyRoughSets TNorm.godel kleeneDienesImplication exNotFrsRel exNotFrsSublattice :=
    ⟨lFuzzyRoughSetOfNegMem isConditionC_godel_kleeneDienes
        (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).1)
        (fun x y ↦ (exNotFrsRel_mem_and_neg_mem x y).2) mRef,
      lFuzzyRoughSetOfNegMem_mem_lFuzzyRoughSets _ _ _ _⟩
  have hmRef : ∀ y : Fin 3, coeLFuzzy mRef y = val7 ((![4, 3, 3] : Fin 3 → Fin 7) y) := by
    intro y; rw [coeLFuzzy_apply]; dsimp only [mRef]; fin_cases y <;> rfl
  have hmL : coeLFuzzy m.1.1 = ![halfUnitInterval, halfUnitInterval, halfUnitInterval] := by
    rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_fst]
    funext x
    rw [lowerApprox_exNotFrsRel_of_val7 (out := ![3, 3, 3]) hmRef (by decide) (by decide)]
    fin_cases x <;> rfl
  have hmU : coeLFuzzy m.1.2 =
      ![threeQuartersUnitInterval, threeQuartersUnitInterval, halfUnitInterval] := by
    rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_snd]
    funext x
    rw [upperApprox_exNotFrsRel_of_val7 (out := ![4, 4, 3]) hmRef (by decide) (by decide)]
    fin_cases x <;> rfl
  have hinf : (exNotFrsAlpha₁ ⊔ exNotDistrC) ⊓ (exNotFrsAlpha₂ ⊔ exNotDistrC) = m := by
    refine ((isGLB_pair_of_val_eq_inf (exNotFrsAlpha₁ ⊔ exNotDistrC)
      (exNotFrsAlpha₂ ⊔ exNotDistrC) m
      (Prod.ext (coeLFuzzy_injective ?_) (coeLFuzzy_injective ?_))).unique
      (isGLB_pair_self (exNotFrsAlpha₁ ⊔ exNotDistrC) (exNotFrsAlpha₂ ⊔ exNotDistrC))).symm
    · rw [hmL]; funext x
      rw [coeLFuzzy_apply]
      change _ = min ((exNotFrsAlpha₁ ⊔ exNotDistrC).1.1 x : I)
        ((exNotFrsAlpha₂ ⊔ exNotDistrC).1.1 x : I)
      rw [← coeLFuzzy_apply, ← coeLFuzzy_apply, exNotDistr_join₁_eq.1, exNotDistr_join₂_eq.1]
      fin_cases x <;> exact (min_self _).symm
    · rw [hmU]; funext x
      rw [coeLFuzzy_apply]
      change _ = min ((exNotFrsAlpha₁ ⊔ exNotDistrC).1.2 x : I)
        ((exNotFrsAlpha₂ ⊔ exNotDistrC).1.2 x : I)
      rw [← coeLFuzzy_apply, ← coeLFuzzy_apply, exNotDistr_join₁_eq.2, exNotDistr_join₂_eq.2]
      fin_cases x
      · exact (min_eq_right (val7_le_of_le (i := 4) (j := 6) (by decide))).symm
      · exact (min_eq_left (val7_le_of_le (i := 4) (j := 6) (by decide))).symm
      · exact (min_self _).symm
  exact ⟨hinf ▸ hmL, hinf ▸ hmU⟩

/-- Conclusions Example (`\label{ex:notdistr}`, `rough.tex:2003–2004, 2052–2058`):
$(\alpha_1 \wedge \alpha_2) \vee c \ne (\alpha_1 \vee c) \wedge (\alpha_2 \vee c)$, so
$(\mathcal{FR}(U, L), \le)$ is not distributive in general. -/
theorem exNotDistr_not_distrib :
    let _ := exNotFrsCompleteLattice
    (exNotFrsAlpha₁ ⊓ exNotFrsAlpha₂) ⊔ exNotDistrC ≠
      (exNotFrsAlpha₁ ⊔ exNotDistrC) ⊓ (exNotFrsAlpha₂ ⊔ exNotDistrC) := by
  dsimp only
  intro heq
  have h0 := congr_fun (congr_arg coeLFuzzy (congr_arg Prod.snd (congr_arg Subtype.val heq))) 0
  rw [exNotDistr_meet_lt_c.2, exNotDistr_c_mem.2, exNotDistr_rhs_eq.2] at h0
  exact (strictMono_val7 (by decide : (3 : Fin 7) < 4)).ne h0

end Example76AndConclusions

section Example77

private noncomputable def val3 : Fin 3 → I := ![0, halfUnitInterval, 1]

private lemma strictMono_val3 : StrictMono val3 := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i <;>
    · rw [← Subtype.coe_lt_coe]
      dsimp only [val3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
      norm_num [coe_halfUnitInterval]

private def symmIdx3 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 1
  | 2 => 0

private lemma symm_val3 (k : Fin 3) : σ (val3 k) = val3 (symmIdx3 k) := by
  fin_cases k <;>
    · apply Subtype.ext
      dsimp only [val3, symmIdx3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
      norm_num [unitInterval.coe_symm_eq, coe_halfUnitInterval]

/-- The finite chain $L = \{0, 0.5, 1\} \subseteq [0, 1]$ from Example 7.7
(`\label{ex:distlattice}`, `rough.tex:1883`). -/
noncomputable def exDistLatticeSublattice : CompleteSublattice I :=
  completeSublatticeOfFinite (Set.finite_range val3) ⟨0, rfl⟩ ⟨2, rfl⟩

/-- `exDistLatticeSublattice` is closed under the standard negator $N(x) = 1 - x$. -/
theorem exDistLattice_mapsTo_neg :
    Set.MapsTo FuzzyNegation.standard exDistLatticeSublattice exDistLatticeSublattice := by
  rintro _ ⟨k, rfl⟩
  rw [FuzzyNegation.standard_apply, symm_val3]
  exact ⟨symmIdx3 k, rfl⟩

/-- The similarity relation $\theta$ on `Fin 3` ($0 = a, 1 = b, 2 = c$) from Example 7.7, Figure 5
(`\label{fig:theta3}`, `rough.tex:1886–1908`). -/
noncomputable def exDistLatticeRel : Fin 3 → Fin 3 → I
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 2 => 1
  | _, _ => halfUnitInterval

private def relIdx77 : Fin 3 → Fin 3 → Fin 3
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 2 => 2
  | _, _ => 1

private lemma exDistLatticeRel_eq_val3 (x y : Fin 3) :
    exDistLatticeRel x y = val3 (relIdx77 x y) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Figure 5 verification: `exDistLatticeRel` is a fuzzy similarity
relation. -/
theorem isSimilarity_exDistLatticeRel : IsSimilarity exDistLatticeRel := by
  rw [isSimilarity_iff, isTSimilarity_iff, isFuzzyReflexive_iff, isFuzzySymmetric_iff,
    isTTransitive_iff]
  have hrefl : ∀ x : Fin 3, relIdx77 x x = 2 := by decide
  have hsymm : ∀ x y : Fin 3, relIdx77 x y = relIdx77 y x := by decide
  have htrans : ∀ x y z : Fin 3, min (relIdx77 x y) (relIdx77 y z) ≤ relIdx77 x z := by decide
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [exDistLatticeRel_eq_val3, hrefl x]; rfl
  · rw [exDistLatticeRel_eq_val3, exDistLatticeRel_eq_val3, hsymm x y]
  · rw [TNorm.godel_apply, exDistLatticeRel_eq_val3, exDistLatticeRel_eq_val3,
      exDistLatticeRel_eq_val3, ← strictMono_val3.monotone.map_min, strictMono_val3.le_iff_le]
    exact htrans x y z

/-- Every entry of `exDistLatticeRel` belongs to $L = \{0, 0.5, 1\}$. -/
theorem exDistLatticeRel_mem (x y : Fin 3) : exDistLatticeRel x y ∈ exDistLatticeSublattice := by
  rw [exDistLatticeRel_eq_val3]; exact ⟨relIdx77 x y, rfl⟩

/-- Complete-lattice instance on $\mathcal{FR}(U, L)$ in Example 7.7 (`\label{ex:distlattice}`,
`rough.tex:1883`) via Theorem 7.4(iii). -/
@[instance_reducible]
noncomputable def exDistLatticeCompleteLattice :
    CompleteLattice (lFuzzyRoughSets TNorm.godel kleeneDienesImplication
      exDistLatticeRel exDistLatticeSublattice) :=
  completeLatticeLFuzzyRoughSets isConditionC_godel_kleeneDienes exDistLattice_mapsTo_neg
    isSimilarity_exDistLatticeRel exDistLatticeRel_mem (Or.inl inferInstance)

private def fig6Tuple : Fin 14 → Fin 3 × Fin 3 × Fin 3 × Fin 3
  | 0 => (0, 0, 0, 0)
  | 1 => (0, 0, 1, 1)
  | 2 => (1, 0, 1, 1)
  | 3 => (0, 0, 2, 1)
  | 4 => (0, 1, 1, 1)
  | 5 => (1, 0, 2, 1)
  | 6 => (1, 1, 1, 1)
  | 7 => (0, 1, 2, 1)
  | 8 => (0, 1, 1, 2)
  | 9 => (1, 1, 2, 1)
  | 10 => (1, 1, 1, 2)
  | 11 => (0, 1, 2, 2)
  | 12 => (1, 1, 2, 2)
  | 13 => (2, 2, 2, 2)

private noncomputable def tupleToPairVal3 (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    (Fin 3 → exDistLatticeSublattice) × (Fin 3 → exDistLatticeSublattice) :=
  (fun x ↦ match x with
    | 0 | 1 => ⟨val3 t.1, ⟨t.1, rfl⟩⟩
    | 2 => ⟨val3 t.2.1, ⟨t.2.1, rfl⟩⟩,
   fun x ↦ match x with
    | 0 | 1 => ⟨val3 t.2.2.1, ⟨t.2.2.1, rfl⟩⟩
    | 2 => ⟨val3 t.2.2.2, ⟨t.2.2.2, rfl⟩⟩)

/-- The 14 explicit fuzzy rough sets appearing in Figure 6 (`\label{fig:lattice}`,
`rough.tex:1941–1958`). -/
noncomputable def exDistLatticePair (k : Fin 14) :
    (Fin 3 → exDistLatticeSublattice) × (Fin 3 → exDistLatticeSublattice) :=
  tupleToPairVal3 (fig6Tuple k)

private lemma tupleToPairVal3_le_iff (t₁ t₂ : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    tupleToPairVal3 t₁ ≤ tupleToPairVal3 t₂ ↔ t₁ ≤ t₂ := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h10 : t₁.1 ≤ t₂.1 := strictMono_val3.le_iff_le.mp (h1 0)
    have h12 : t₁.2.1 ≤ t₂.2.1 := strictMono_val3.le_iff_le.mp (h1 2)
    have h20 : t₁.2.2.1 ≤ t₂.2.2.1 := strictMono_val3.le_iff_le.mp (h2 0)
    have h22 : t₁.2.2.2 ≤ t₂.2.2.2 := strictMono_val3.le_iff_le.mp (h2 2)
    exact ⟨h10, h12, h20, h22⟩
  · rcases h with ⟨h10, h12, h20, h22⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · fin_cases x <;> exact strictMono_val3.monotone (by assumption)
    · fin_cases x <;> exact strictMono_val3.monotone (by assumption)

private def lowIdx77 (f : Fin 3 → Fin 3) (x : Fin 3) : Fin 3 :=
  min (max (symmIdx3 (relIdx77 x 0)) (f 0))
    (min (max (symmIdx3 (relIdx77 x 1)) (f 1)) (max (symmIdx3 (relIdx77 x 2)) (f 2)))

private def upIdx77 (f : Fin 3 → Fin 3) (x : Fin 3) : Fin 3 :=
  max (min (relIdx77 x 0) (f 0))
    (max (min (relIdx77 x 1) (f 1)) (min (relIdx77 x 2) (f 2)))

private lemma lowerApprox_exDistLattice_eq_val3 (f : Fin 3 → Fin 3) (x : Fin 3) :
    fuzzyLowerApprox kleeneDienesImplication exDistLatticeRel (fun y ↦ val3 (f y)) x =
      val3 (lowIdx77 f x) := by
  rw [fuzzyLowerApprox_apply, iInf_fin3]
  simp only [kleeneDienesImplication_apply, exDistLatticeRel_eq_val3, symm_val3,
    ← strictMono_val3.monotone.map_max, ← strictMono_val3.monotone.map_min, lowIdx77]

private lemma upperApprox_exDistLattice_eq_val3 (f : Fin 3 → Fin 3) (x : Fin 3) :
    fuzzyUpperApprox TNorm.godel exDistLatticeRel (fun y ↦ val3 (f y)) x =
      val3 (upIdx77 f x) := by
  rw [fuzzyUpperApprox_apply, iSup_fin3]
  simp only [TNorm.godel_apply, exDistLatticeRel_eq_val3,
    ← strictMono_val3.monotone.map_min, ← strictMono_val3.monotone.map_max, upIdx77]

private def refIdxOfFig6 : Fin 14 → Fin 3 → Fin 3
  | 0 => ![0, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![1, 1, 0]
  | 3 => ![0, 2, 0]
  | 4 => ![0, 0, 1]
  | 5 => ![1, 2, 0]
  | 6 => ![1, 1, 1]
  | 7 => ![0, 2, 1]
  | 8 => ![0, 0, 2]
  | 9 => ![1, 2, 1]
  | 10 => ![1, 1, 2]
  | 11 => ![0, 2, 2]
  | 12 => ![1, 2, 2]
  | 13 => ![2, 2, 2]

/-- Figure 6 enumeration (`\label{fig:lattice}`, `rough.tex:1941–1958`): exact 14-element
characterization of $\mathcal{FR}(U, L)$ in Example 7.7. -/
theorem mem_lFuzzyRoughSets_exDistLattice_iff
    {p : (Fin 3 → exDistLatticeSublattice) × (Fin 3 → exDistLatticeSublattice)} :
    p ∈ lFuzzyRoughSets TNorm.godel kleeneDienesImplication
        exDistLatticeRel exDistLatticeSublattice ↔
      ∃ k : Fin 14, p = exDistLatticePair k := by
  have hsurj : ∀ y : exDistLatticeSublattice, ∃ i : Fin 3, val3 i = (y : I) := by
    rintro ⟨y, i, rfl⟩; exact ⟨i, rfl⟩
  have h14 : ∀ k : Fin 14,
      (∀ x : Fin 3, lowIdx77 (refIdxOfFig6 k) x =
        (match x with | 0 | 1 => (fig6Tuple k).1 | 2 => (fig6Tuple k).2.1)) ∧
      (∀ x : Fin 3, upIdx77 (refIdxOfFig6 k) x =
        (match x with | 0 | 1 => (fig6Tuple k).2.2.1 | 2 => (fig6Tuple k).2.2.2)) := by
    decide
  have h27 : ∀ f : Fin 3 → Fin 3, ∃ k : Fin 14,
      (∀ x : Fin 3, lowIdx77 f x =
        (match x with | 0 | 1 => (fig6Tuple k).1 | 2 => (fig6Tuple k).2.1)) ∧
      (∀ x : Fin 3, upIdx77 f x =
        (match x with | 0 | 1 => (fig6Tuple k).2.2.1 | 2 => (fig6Tuple k).2.2.2)) := by
    decide
  refine ⟨?_, ?_⟩
  · intro hp
    rcases mem_lFuzzyRoughSets_iff.mp hp with ⟨f, h1, h2⟩
    let idx : Fin 3 → Fin 3 := fun x ↦ (hsurj (f x)).choose
    have hidx : coeLFuzzy f = fun x ↦ val3 (idx x) :=
      funext fun x ↦ (coeLFuzzy_apply f x).trans (hsurj (f x)).choose_spec.symm
    rcases h27 idx with ⟨k, hk1, hk2⟩
    refine ⟨k, Prod.ext (coeLFuzzy_injective (funext fun x ↦ ?_))
      (coeLFuzzy_injective (funext fun x ↦ ?_))⟩
    · rw [congr_fun h1 x, hidx, lowerApprox_exDistLattice_eq_val3, hk1 x, coeLFuzzy_apply]
      fin_cases x <;> rfl
    · rw [congr_fun h2 x, hidx, upperApprox_exDistLattice_eq_val3, hk2 x, coeLFuzzy_apply]
      fin_cases x <;> rfl
  · rintro ⟨k, rfl⟩
    rw [mem_lFuzzyRoughSets_iff]
    let fRef : Fin 3 → exDistLatticeSublattice :=
      fun x ↦ ⟨val3 (refIdxOfFig6 k x), ⟨refIdxOfFig6 k x, rfl⟩⟩
    have hcoe : coeLFuzzy fRef = fun x ↦ val3 (refIdxOfFig6 k x) :=
      funext fun x ↦ coeLFuzzy_apply fRef x
    refine ⟨fRef, funext fun x ↦ ?_, funext fun x ↦ ?_⟩
    · rw [hcoe, lowerApprox_exDistLattice_eq_val3, (h14 k).1 x, coeLFuzzy_apply]
      fin_cases x <;> rfl
    · rw [hcoe, upperApprox_exDistLattice_eq_val3, (h14 k).2 x, coeLFuzzy_apply]
      fin_cases x <;> rfl

private lemma fig6Tuple_injective : Function.Injective fig6Tuple := by
  intro i j h
  have h1 : (fig6Tuple i).1 = (fig6Tuple j).1 := congr_arg Prod.fst h
  have h2 : (fig6Tuple i).2.1 = (fig6Tuple j).2.1 := congr_arg (fun t ↦ t.2.1) h
  have h3 : (fig6Tuple i).2.2.1 = (fig6Tuple j).2.2.1 := congr_arg (fun t ↦ t.2.2.1) h
  have h4 : (fig6Tuple i).2.2.2 = (fig6Tuple j).2.2.2 := congr_arg (fun t ↦ t.2.2.2) h
  revert i j h1 h2 h3 h4; decide

private noncomputable def exDistLatticeOrderIso :
    lFuzzyRoughSets TNorm.godel kleeneDienesImplication
        exDistLatticeRel exDistLatticeSublattice ≃o Set.range fig6Tuple where
  toFun p := ⟨fig6Tuple (mem_lFuzzyRoughSets_exDistLattice_iff.mp p.2).choose,
    ⟨_, rfl⟩⟩
  invFun t := ⟨tupleToPairVal3 t.1,
    mem_lFuzzyRoughSets_exDistLattice_iff.mpr
      (by rcases t.2 with ⟨k, hk⟩; exact ⟨k, by rw [← hk]; rfl⟩)⟩
  left_inv p := Subtype.ext (mem_lFuzzyRoughSets_exDistLattice_iff.mp p.2).choose_spec.symm
  right_inv t := by
    rcases t with ⟨t0, k, hk⟩
    apply Subtype.ext
    dsimp only
    have hmem : tupleToPairVal3 t0 ∈ lFuzzyRoughSets TNorm.godel
        kleeneDienesImplication exDistLatticeRel exDistLatticeSublattice :=
      mem_lFuzzyRoughSets_exDistLattice_iff.mpr ⟨k, by rw [← hk]; rfl⟩
    have hspec := (mem_lFuzzyRoughSets_exDistLattice_iff.mp hmem).choose_spec
    have h1 : exDistLatticePair (mem_lFuzzyRoughSets_exDistLattice_iff.mp hmem).choose =
        exDistLatticePair k :=
      hspec.symm.trans (congrArg tupleToPairVal3 hk.symm)
    have hinj : Function.Injective tupleToPairVal3 := fun t₁ t₂ h ↦ by
      have hp1 := Prod.mk.inj h
      have h10 : val3 t₁.1 = val3 t₂.1 := congr_arg Subtype.val (congr_fun hp1.1 0)
      have h12 : val3 t₁.2.1 = val3 t₂.2.1 := congr_arg Subtype.val (congr_fun hp1.1 2)
      have h20 : val3 t₁.2.2.1 = val3 t₂.2.2.1 := congr_arg Subtype.val (congr_fun hp1.2 0)
      have h22 : val3 t₁.2.2.2 = val3 t₂.2.2.2 := congr_arg Subtype.val (congr_fun hp1.2 2)
      exact Prod.ext (strictMono_val3.injective h10)
        (Prod.ext (strictMono_val3.injective h12)
          (Prod.ext (strictMono_val3.injective h20) (strictMono_val3.injective h22)))
    exact (congrArg fig6Tuple (fig6Tuple_injective (hinj h1))).trans hk
  map_rel_iff' {p q} := by
    have hp := (mem_lFuzzyRoughSets_exDistLattice_iff.mp p.2).choose_spec
    have hq := (mem_lFuzzyRoughSets_exDistLattice_iff.mp q.2).choose_spec
    change fig6Tuple _ ≤ fig6Tuple _ ↔ p.1 ≤ q.1
    rw [← tupleToPairVal3_le_iff]
    change exDistLatticePair _ ≤ exDistLatticePair _ ↔ p.1 ≤ q.1
    rw [← hp, ← hq]

/-- Figure 6 cardinality (`\label{fig:lattice}`, `rough.tex:1910–1961`): the lattice
$(\mathcal{FR}(U, L), \le)$ in Example 7.7 has 14 elements. -/
theorem natCard_lFuzzyRoughSets_exDistLattice :
    Nat.card (lFuzzyRoughSets TNorm.godel kleeneDienesImplication
      exDistLatticeRel exDistLatticeSublattice) = 14 := by
  rw [Nat.card_congr exDistLatticeOrderIso.toEquiv,
    Nat.card_congr (Equiv.ofInjective fig6Tuple fig6Tuple_injective).symm, Nat.card_fin]

private lemma tupleToPairVal3_inf (t₁ t₂ : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    tupleToPairVal3 (t₁ ⊓ t₂) =
      ((tupleToPairVal3 t₁).1 ⊓ (tupleToPairVal3 t₂).1,
       (tupleToPairVal3 t₁).2 ⊓ (tupleToPairVal3 t₂).2) := by
  refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_) <;>
    · fin_cases x <;> exact Subtype.ext strictMono_val3.monotone.map_min

private lemma tupleToPairVal3_sup (t₁ t₂ : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    tupleToPairVal3 (t₁ ⊔ t₂) =
      ((tupleToPairVal3 t₁).1 ⊔ (tupleToPairVal3 t₂).1,
       (tupleToPairVal3 t₁).2 ⊔ (tupleToPairVal3 t₂).2) := by
  refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_) <;>
    · fin_cases x <;> exact Subtype.ext strictMono_val3.monotone.map_max

/-- Example 7.7 (`\label{ex:distlattice}`, `rough.tex:1881–1963`): $(\mathcal{FR}(U, L), \le)$ is
a distributive lattice. -/
theorem exDistLattice_distrib :
    let _ := exDistLatticeCompleteLattice
    ∀ α β γ : lFuzzyRoughSets TNorm.godel kleeneDienesImplication
        exDistLatticeRel exDistLatticeSublattice,
      (α ⊓ β) ⊔ γ = (α ⊔ γ) ⊓ (β ⊔ γ) := by
  dsimp only
  intro α β γ
  have hinf_closed : ∀ i j : Fin 14, ∃ k : Fin 14, fig6Tuple k = fig6Tuple i ⊓ fig6Tuple j := by
    decide
  have hsup_closed : ∀ i j : Fin 14, ∃ k : Fin 14, fig6Tuple k = fig6Tuple i ⊔ fig6Tuple j := by
    decide
  have hinf_mem : ∀ x y : lFuzzyRoughSets TNorm.godel kleeneDienesImplication
      exDistLatticeRel exDistLatticeSublattice,
      (x.1.1 ⊓ y.1.1, x.1.2 ⊓ y.1.2) ∈ lFuzzyRoughSets TNorm.godel kleeneDienesImplication
        exDistLatticeRel exDistLatticeSublattice := fun x y ↦ by
    rcases mem_lFuzzyRoughSets_exDistLattice_iff.mp x.2 with ⟨i, hi⟩
    rcases mem_lFuzzyRoughSets_exDistLattice_iff.mp y.2 with ⟨j, hj⟩
    rcases hinf_closed i j with ⟨k, hk⟩
    refine mem_lFuzzyRoughSets_exDistLattice_iff.mpr ⟨k, ?_⟩
    rw [hi, hj]
    dsimp only [exDistLatticePair]
    rw [← tupleToPairVal3_inf, ← hk]
  have hsup_mem : ∀ x y : lFuzzyRoughSets TNorm.godel kleeneDienesImplication
      exDistLatticeRel exDistLatticeSublattice,
      (x.1.1 ⊔ y.1.1, x.1.2 ⊔ y.1.2) ∈ lFuzzyRoughSets TNorm.godel kleeneDienesImplication
        exDistLatticeRel exDistLatticeSublattice := fun x y ↦ by
    rcases mem_lFuzzyRoughSets_exDistLattice_iff.mp x.2 with ⟨i, hi⟩
    rcases mem_lFuzzyRoughSets_exDistLattice_iff.mp y.2 with ⟨j, hj⟩
    rcases hsup_closed i j with ⟨k, hk⟩
    refine mem_lFuzzyRoughSets_exDistLattice_iff.mpr ⟨k, ?_⟩
    rw [hi, hj]
    dsimp only [exDistLatticePair]
    rw [← tupleToPairVal3_sup, ← hk]
  have hinf_eq : ∀ x y : lFuzzyRoughSets TNorm.godel kleeneDienesImplication
      exDistLatticeRel exDistLatticeSublattice,
      (exDistLatticeCompleteLattice.inf x y).1 = (x.1.1 ⊓ y.1.1, x.1.2 ⊓ y.1.2) :=
    fun x y ↦ inf_eq_componentwise_of_mem isConditionC_godel_kleeneDienes exDistLattice_mapsTo_neg
      isSimilarity_exDistLatticeRel exDistLatticeRel_mem (Or.inl inferInstance) (hinf_mem x y)
  have hsup_eq : ∀ x y : lFuzzyRoughSets TNorm.godel kleeneDienesImplication
      exDistLatticeRel exDistLatticeSublattice,
      (exDistLatticeCompleteLattice.sup x y).1 = (x.1.1 ⊔ y.1.1, x.1.2 ⊔ y.1.2) :=
    fun x y ↦ sup_eq_componentwise_of_mem isConditionC_godel_kleeneDienes exDistLattice_mapsTo_neg
      isSimilarity_exDistLatticeRel exDistLatticeRel_mem (Or.inl inferInstance) (hsup_mem x y)
  apply Subtype.ext
  change (exDistLatticeCompleteLattice.sup (exDistLatticeCompleteLattice.inf α β) γ).1 =
    (exDistLatticeCompleteLattice.inf (exDistLatticeCompleteLattice.sup α γ)
      (exDistLatticeCompleteLattice.sup β γ)).1
  rw [hsup_eq, hinf_eq, hinf_eq, hsup_eq, hsup_eq]
  refine Prod.ext (funext fun x ↦ Subtype.ext ?_) (funext fun x ↦ Subtype.ext ?_)
  · exact sup_inf_right (α.1.1 x : I) (β.1.1 x : I) (γ.1.1 x : I)
  · exact sup_inf_right (α.1.2 x : I) (β.1.2 x : I) (γ.1.2 x : I)

end Example77

end Papers.arxiv_2309_04280
