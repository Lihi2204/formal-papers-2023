module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Duentsch, Rafal Gruszczynski, Paula
   Menchon, "Betweenness algebras", arXiv:2309.00159 (v1), https://arxiv.org/abs/2309.00159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2309_00159.ComplexAlgebras
public import Papers.arxiv_2309_00159.NonDefinability
public import Papers.arxiv_2309_00159.Representation

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Linarith

/-!
# Concrete Ordered Betweenness Frames and Canonical Ultrafilter Examples

This module formalizes the concrete linear-order betweenness frames and full complex betweenness
algebra examples in Ivo Düntsch, Rafał Gruszczyński, and Paula Menchón, *Betweenness algebras*
(`arXiv:2309.00159v1`), covering the real unit intervals $[0, 1]$ and $[0, 1)$, the natural
numbers $(\mathbb{N}, \le)$, the integers $(\mathbb{Z}, \le)$ (and general $\omega^\ast + \omega$
chains), and the rational numbers $(\mathbb{Q}, \le)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_00159.IsFreeSetUltrafilter`,
  `Papers.arxiv_2309_00159.IsFreeSetUltrafilter.infinite_of_mem`,
  `Papers.arxiv_2309_00159.IsFreeSetUltrafilter.cofinite_mem`,
  `Papers.arxiv_2309_00159.IsFreeSetUltrafilter.ne_principalPoint`,
  `Papers.arxiv_2309_00159.exists_isFreeSetUltrafilter_mem_of_infinite`: free (non-principal)
  ultrafilters in `StoneSpectrum (Set W)` and extension of infinite subsets to free ultrafilters.
- `Papers.arxiv_2309_00159.UnitClosed`, `Papers.arxiv_2309_00159.UnitHalfOpen`,
  `Papers.arxiv_2309_00159.ex611_suff_endpoints`,
  `Papers.arxiv_2309_00159.ex611_unitClosed_suff_eq_univ_iff`,
  `Papers.arxiv_2309_00159.ex611_unitClosed_preimage_univ`,
  `Papers.arxiv_2309_00159.ex611_unitHalfOpen_preimage_univ`,
  `Papers.arxiv_2309_00159.ex611_unitHalfOpen_uncountable_atoms`: sufficiency preimage of `⊤`
  on $[0, 1]$ versus its uncountable-atom subframe $[0, 1)$.
- `Papers.arxiv_2309_00159.ex86_possBetw_infinite`,
  `Papers.arxiv_2309_00159.ex86_suffBetw_infinite`,
  `Papers.arxiv_2309_00159.ex86_canonQ_free`,
  `Papers.arxiv_2309_00159.ex86_not_canonS_free`,
  `Papers.arxiv_2309_00159.ex_notMIA`,
  `Papers.arxiv_2309_00159.ex86_canonQ_principal_free`: cofinality, cofinite possibility,
  empty sufficiency, non-MIA behavior, and free-ultrafilter cluster at infinity on
  $(\mathbb{N}, B_\le)$.
- `Papers.arxiv_2309_00159.evenIntSet`, `Papers.arxiv_2309_00159.oddIntSet`,
  `Papers.arxiv_2309_00159.ex88ParitySubalgebra`,
  `Papers.arxiv_2309_00159.ex88_univBool_suffBetw`,
  `Papers.arxiv_2309_00159.ex88_finite_suffBetw`,
  `Papers.arxiv_2309_00159.ex88_canonS_imp_principal`,
  `Papers.arxiv_2309_00159.ex_Z_free_canonQ_not_canonS`,
  `Papers.arxiv_2309_00159.ex88_omegaStar_add_omega`: four-element parity PS-subalgebra of
  $\mathfrak{Cm}^{ps}(\mathbb{Z}, B_\le)$, finiteness of nonempty sufficiency intervals, and
  principality of the middle argument of $S_{\llbracket B_\le \rrbracket}$.
- `Papers.arxiv_2309_00159.ex89_suffBetw_Iio_Ioi`,
  `Papers.arxiv_2309_00159.ex89_exists_free_canonS`,
  `Papers.arxiv_2309_00159.ex89_suffBetw_Ioo_Ioo`,
  `Papers.arxiv_2309_00159.ex89_canonS_of_mem_Ioo`,
  `Papers.arxiv_2309_00159.erratum3_ex89_literal_order_false`,
  `Papers.arxiv_2309_00159.erratum3_ex89_counterexample`: nonemptiness of
  $S_{\llbracket B_\le \rrbracket}$ on triples of free ultrafilters over $(\mathbb{Q}, B_\le)$,
  general open-interval criteria, and refutation of the transposed argument order.

## Source correspondence

- `part_1.tex` (`arXiv:2309.00159v1`):
  - Section 6, Example 6.11 (`lines 946–954`): `UnitClosed`, `UnitHalfOpen`, `zeroUnitClosed`,
    `oneUnitClosed`, `unitHalfOpenIncl`, `orderBetweenness_unitHalfOpen_iff`,
    `isStrongBetweennessRel_unitClosed`, `ex611_endpoints_atoms_disjoint`,
    `ex611_suff_endpoints`, `ex611_unitClosed_suff_eq_univ_iff`,
    `ex611_unitClosed_suff_eq_univ_pair_iff`, `ex611_unitClosed_preimage_univ`,
    `isStrongBetweennessRel_unitHalfOpen`, `ex611_unitHalfOpen_preimage_univ`,
    `ex611_unitHalfOpen_uncountable_atoms`.
  - Section 8, Example 8.6 (`\label{ex:notMIA}`, `lines 1349–1354`):
    `isStrongBetweennessRel_nat`, `isBetweennessRel_nat`, `ex86_infinite_cofinal`,
    `ex86_mem_possBetw_infinite_iff`, `ex86_possBetw_infinite`, `ex86_possBetw_cofinite`,
    `ex86_suffBetw_infinite`, `ex86_canonQ_free`, `ex86_not_canonS_free`, `ex_notMIA`,
    `ex86_canonQ_principal_free`.
  - Section 8, Example 8.8 (`\label{ex:Z}`, `lines 1437–1446`): `evenIntSet`, `oddIntSet`,
    `ex88_possBetw_parity`, `ex88_suffBetw_parity`, `ex88ParitySubalgebra`,
    `natCard_ex88ParitySubalgebra`, `ex88_univBool_suffBetw`, `ex88_finite_suffBetw`,
    `ex88_canonS_imp_principal`, `ex_Z_free_canonQ_not_canonS`, `ex88_omegaStar_add_omega`.
  - Section 8, Example 8.9 (`lines 1448–1450`): `isStrongBetweennessRel_rat`,
    `ex89_suffBetw_Iio_Ioi`, `ex89_exists_free_canonS`, `ex89_suffBetw_Ioo_Ioo`,
    `ex89_canonS_of_mem_Ioo`.

## Formalization Notes

- Example 8.9 (`part_1.tex:1449`, final sentence) writes
  $S_{\llbracket B\rrbracket}(\mathscr{U}_1, \mathscr{U}_2, \mathscr{U})$ instead of the
  middle-slot order $S_{\llbracket B\rrbracket}(\mathscr{U}_1, \mathscr{U}, \mathscr{U}_2)$ for
  ultrafilters containing $(r, p)$, $(q, s)$, and $(p, q)$ with $r < p < q < s$. Under the
  Section 7 convention $S_g(\mathscr{U}_1, \mathscr{U}_2, \mathscr{U}_3) \iff
  g[\mathscr{U}_1 \times \mathscr{U}_3] \cap \mathscr{U}_2 \neq \emptyset$, the literal order
  fails for every such triple (`erratum3_ex89_literal_order_false`,
  `erratum3_ex89_counterexample`), whereas the repaired middle-slot order holds
  (`ex89_canonS_of_mem_Ioo`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_00159

/-! ### Free ultrafilters on power-set Boolean algebras -/

section FreeSetUltrafilters

/-- Predicate asserting that `U : StoneSpectrum (Set W)` is a free (non-principal) ultrafilter on
`Set W`, i.e., `U` contains no singleton `{w}`. -/
def IsFreeSetUltrafilter {W : Type*} (U : StoneSpectrum (Set W)) : Prop :=
  ∀ w : W, ({w} : Set W) ∉ U

lemma isFreeSetUltrafilter_def {W : Type*} (U : StoneSpectrum (Set W)) :
    IsFreeSetUltrafilter U = (∀ w : W, ({w} : Set W) ∉ U) := Eq.refl _

@[simp, grind =] theorem isFreeSetUltrafilter_iff {W : Type*} {U : StoneSpectrum (Set W)} :
    IsFreeSetUltrafilter U ↔ ∀ w : W, ({w} : Set W) ∉ U := Iff.rfl

/-- A free ultrafilter on `Set W` is distinct from every principal ultrafilter
`StoneSpectrum.principalPoint w`. -/
theorem IsFreeSetUltrafilter.ne_principalPoint {W : Type*} {U : StoneSpectrum (Set W)}
    (hU : IsFreeSetUltrafilter U) (w : W) :
    U ≠ StoneSpectrum.principalPoint w := by
  intro hEq
  have hw : ({w} : Set W) ∈ StoneSpectrum.principalPoint w :=
    StoneSpectrum.mem_principalPoint_iff.mpr (Set.mem_singleton w)
  exact hU w (hEq ▸ hw)

/-- `U : StoneSpectrum (Set W)` is a free ultrafilter if and only if it is not equal to
`StoneSpectrum.principalPoint w` for any `w : W`. -/
theorem isFreeSetUltrafilter_iff_forall_ne_principalPoint {W : Type*}
    {U : StoneSpectrum (Set W)} :
    IsFreeSetUltrafilter U ↔ ∀ w : W, U ≠ StoneSpectrum.principalPoint w := by
  refine ⟨fun hU ↦ hU.ne_principalPoint, fun hne w hw ↦ hne w ?_⟩
  refine SetLike.ext fun S ↦ ?_
  rw [StoneSpectrum.mem_principalPoint_iff]
  refine ⟨fun hS ↦ ?_, fun hwS ↦ U.mem_of_le (Set.singleton_subset_iff.mpr hwS) hw⟩
  by_contra hnot
  have hsub : ({w} : Set W) ⊆ Sᶜ := Set.singleton_subset_iff.mpr hnot
  exact (StoneSpectrum.compl_mem_iff.mp (U.mem_of_le hsub hw)) hS

/-- No finite subset of `W` belongs to a free ultrafilter on `Set W`. -/
theorem IsFreeSetUltrafilter.finite_notMem {W : Type*} {U : StoneSpectrum (Set W)}
    (hU : IsFreeSetUltrafilter U) {S : Set W} (hS : S.Finite) :
    S ∉ U := by
  refine Set.Finite.induction_on S hS U.bot_notMem fun {a s} _ _ ih hmem ↦ ?_
  have hunion : ({a} : Set W) ⊔ s ∈ U := by
    simpa [Set.singleton_union] using hmem
  rcases U.sup_mem_iff.mp hunion with ha | hs
  · exact hU a ha
  · exact ih hs

/-- Every set belonging to a free ultrafilter on `Set W` is infinite. -/
theorem IsFreeSetUltrafilter.infinite_of_mem {W : Type*} {U : StoneSpectrum (Set W)}
    (hU : IsFreeSetUltrafilter U) {S : Set W} (hS : S ∈ U) :
    S.Infinite :=
  fun hfin ↦ hU.finite_notMem hfin hS

/-- Every cofinite subset of `W` belongs to every free ultrafilter on `Set W`. -/
theorem IsFreeSetUltrafilter.cofinite_mem {W : Type*} {U : StoneSpectrum (Set W)}
    (hU : IsFreeSetUltrafilter U) {S : Set W} (hS : Sᶜ.Finite) :
    S ∈ U := by
  rcases U.mem_or_compl_mem S with hmem | hcmem
  · exact hmem
  · exact False.elim (hU.finite_notMem hS hcmem)

/-- Every infinite subset `S : Set W` extends to a free ultrafilter `U : StoneSpectrum (Set W)`
containing `S`. -/
theorem exists_isFreeSetUltrafilter_mem_of_infinite {W : Type*} {S : Set W} (hS : S.Infinite) :
    ∃ U : StoneSpectrum (Set W), IsFreeSetUltrafilter U ∧ S ∈ U := by
  have hne : (Filter.principal S ⊓ Filter.cofinite).NeBot := by
    rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, Filter.mem_inf_iff]
    rintro ⟨A, hA, B, hB, hAB⟩
    rw [Filter.mem_principal] at hA
    rw [Filter.mem_cofinite] at hB
    have hsub : S ⊆ Bᶜ := fun x hxS hxB ↦ by
      have hxEmpty : x ∈ (∅ : Set W) := hAB ▸ ⟨hA hxS, hxB⟩
      exact Set.notMem_empty x hxEmpty
    exact hS (hB.subset hsub)
  obtain ⟨F, hF⟩ := Ultrafilter.exists_le (Filter.principal S ⊓ Filter.cofinite)
  let U : StoneSpectrum (Set W) := (StoneSpectrum.equivUltrafilter W).symm F
  have hle_princ : (F : Filter W) ≤ Filter.principal S := hF.trans inf_le_left
  have hle_cof : (F : Filter W) ≤ Filter.cofinite := hF.trans inf_le_right
  refine ⟨U, fun w hwU ↦ ?_, ?_⟩
  · have hwF : ({w} : Set W) ∈ F := (StoneSpectrum.mem_equivUltrafilter_symm_iff).mp hwU
    have hwc_cof : ({w} : Set W)ᶜ ∈ (Filter.cofinite : Filter W) := by
      rw [Filter.mem_cofinite, compl_compl]
      exact Set.finite_singleton w
    have hwcF : ({w} : Set W)ᶜ ∈ F := hle_cof hwc_cof
    have hbot : (∅ : Set W) ∈ (F : Filter W) := by
      rw [← Set.inter_compl_self ({w} : Set W)]
      exact Filter.inter_mem hwF hwcF
    exact F.neBot.ne (Filter.empty_mem_iff_bot.mp hbot)
  · have hSF : S ∈ F := hle_princ (Filter.mem_principal_self S)
    exact (StoneSpectrum.mem_equivUltrafilter_symm_iff).mpr hSF

/-- Every infinite type `W` admits a free ultrafilter in `StoneSpectrum (Set W)`. -/
theorem exists_isFreeSetUltrafilter (W : Type*) [Infinite W] :
    ∃ U : StoneSpectrum (Set W), IsFreeSetUltrafilter U := by
  obtain ⟨U, hU, _⟩ := exists_isFreeSetUltrafilter_mem_of_infinite (W := W) Set.infinite_univ
  exact ⟨U, hU⟩

end FreeSetUltrafilters

/-! ### Closed unit interval `[0, 1]` versus half-open unit interval `[0, 1)` -/

section RealUnitIntervals

/-- Closed real unit interval `[0, 1]` as a linear-order carrier. -/
abbrev UnitClosed : Type := Set.Icc (0 : ℝ) 1

/-- Half-open real unit interval `[0, 1)` as a linear-order carrier. -/
abbrev UnitHalfOpen : Type := Set.Ico (0 : ℝ) 1

/-- Left endpoint `0` of `UnitClosed`. -/
def zeroUnitClosed : UnitClosed := ⟨0, ⟨le_rfl, zero_le_one⟩⟩

lemma zeroUnitClosed_def : zeroUnitClosed = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Eq.refl _

@[simp, grind =] theorem coe_zeroUnitClosed : (zeroUnitClosed : ℝ) = 0 := Eq.refl _

/-- Right endpoint `1` of `UnitClosed`. -/
def oneUnitClosed : UnitClosed := ⟨1, ⟨zero_le_one, le_rfl⟩⟩

lemma oneUnitClosed_def : oneUnitClosed = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := Eq.refl _

@[simp, grind =] theorem coe_oneUnitClosed : (oneUnitClosed : ℝ) = 1 := Eq.refl _

private lemma zeroUnitClosed_le (u : UnitClosed) : zeroUnitClosed ≤ u := u.2.1

private lemma le_oneUnitClosed (u : UnitClosed) : u ≤ oneUnitClosed := u.2.2

private lemma zeroUnitClosed_ne_oneUnitClosed : zeroUnitClosed ≠ oneUnitClosed := by
  intro h
  have hval : (0 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at hval

/-- Canonical inclusion of `UnitHalfOpen` (`[0, 1)`) into `UnitClosed` (`[0, 1]`). -/
def unitHalfOpenIncl (u : UnitHalfOpen) : UnitClosed :=
  ⟨u.1, ⟨u.2.1, u.2.2.le⟩⟩

lemma unitHalfOpenIncl_def (u : UnitHalfOpen) :
    unitHalfOpenIncl u = ⟨u.1, ⟨u.2.1, u.2.2.le⟩⟩ := Eq.refl _

@[simp, grind =] theorem coe_unitHalfOpenIncl (u : UnitHalfOpen) :
    (unitHalfOpenIncl u : ℝ) = u.1 := Eq.refl _

/-- `unitHalfOpenIncl` is injective. -/
theorem unitHalfOpenIncl_injective : Function.Injective unitHalfOpenIncl :=
  fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : UnitClosed → ℝ) h)

/-- `(UnitHalfOpen, orderBetweenness UnitHalfOpen)` is the induced subframe of
`(UnitClosed, orderBetweenness UnitClosed)` along `unitHalfOpenIncl`. -/
theorem orderBetweenness_unitHalfOpen_iff (x y z : UnitHalfOpen) :
    orderBetweenness UnitHalfOpen x y z ↔
      orderBetweenness UnitClosed (unitHalfOpenIncl x) (unitHalfOpenIncl y)
        (unitHalfOpenIncl z) := by
  rw [orderBetweenness_iff, orderBetweenness_iff]
  rfl

/-- `orderBetweenness UnitClosed` on `[0, 1]` is a strong betweenness relation. -/
theorem isStrongBetweennessRel_unitClosed :
    IsStrongBetweennessRel (orderBetweenness UnitClosed) :=
  isStrongBetweennessRel_orderBetweenness UnitClosed

/-- `orderBetweenness UnitClosed` on `[0, 1]` is a betweenness relation. -/
theorem isBetweennessRel_unitClosed : IsBetweennessRel (orderBetweenness UnitClosed) :=
  prop_B_from_poset UnitClosed

/-- The full complex PS-algebra of `(UnitClosed, orderBetweenness UnitClosed)` is a strong
betweenness algebra. -/
theorem isStrongBetweennessAlgebra_fullComplexPS_unitClosed :
    IsStrongBetweennessAlgebra (fullComplexPS (orderBetweenness UnitClosed)) :=
  th_full_complex_is_strong_BTA isStrongBetweennessRel_unitClosed

/-- The full complex PS-algebra of `(UnitClosed, orderBetweenness UnitClosed)` is a betweenness
algebra. -/
theorem isBetweennessAlgebra_fullComplexPS_unitClosed :
    IsBetweennessAlgebra (fullComplexPS (orderBetweenness UnitClosed)) :=
  th_full_complex_is_BTA isBetweennessRel_unitClosed

/-- The endpoint singletons `{zeroUnitClosed}` and `{oneUnitClosed}` are disjoint atoms of
`Set UnitClosed`. -/
theorem ex611_endpoints_atoms_disjoint :
    IsAtom ({zeroUnitClosed} : Set UnitClosed) ∧
      IsAtom ({oneUnitClosed} : Set UnitClosed) ∧
      Disjoint ({zeroUnitClosed} : Set UnitClosed) ({oneUnitClosed} : Set UnitClosed) :=
  ⟨Set.isAtom_singleton zeroUnitClosed, Set.isAtom_singleton oneUnitClosed,
    Set.disjoint_singleton.mpr zeroUnitClosed_ne_oneUnitClosed⟩

/-- On `[0, 1]`, the sufficiency operator sends `{0}` and `{1}` to the whole interval `[0, 1]`. -/
theorem ex611_suff_endpoints :
    suffBetw (orderBetweenness UnitClosed) {zeroUnitClosed} {oneUnitClosed} = Set.univ := by
  ext u
  simp only [mem_suffBetw_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, forall_eq,
    orderBetweenness_iff]
  exact Or.inl ⟨zeroUnitClosed_le u, le_oneUnitClosed u⟩

/-- For nonempty subsets `X, Y ⊆ [0, 1]`, `suffBetw (orderBetweenness UnitClosed) X Y = Set.univ`
holds if and only if `(X, Y) = ({0}, {1})` or `(X, Y) = ({1}, {0})`. -/
theorem ex611_unitClosed_suff_eq_univ_iff {X Y : Set UnitClosed}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    suffBetw (orderBetweenness UnitClosed) X Y = Set.univ ↔
      (X = {zeroUnitClosed} ∧ Y = {oneUnitClosed}) ∨
        (X = {oneUnitClosed} ∧ Y = {zeroUnitClosed}) := by
  refine ⟨fun hsuff ↦ ?_, fun h ↦ ?_⟩
  · have hmem : ∀ u x y, x ∈ X → y ∈ Y → orderBetweenness UnitClosed x u y := fun u x y hx hy ↦
      mem_suffBetw_iff.mp (hsuff ▸ Set.mem_univ u) x hx y hy
    have h0 : ∀ x ∈ X, ∀ y ∈ Y, x = zeroUnitClosed ∨ y = zeroUnitClosed := by
      intro x hx y hy
      rcases orderBetweenness_iff.mp (hmem zeroUnitClosed x y hx hy) with ⟨hx0, _⟩ | ⟨hy0, _⟩
      · exact Or.inl (le_antisymm hx0 (zeroUnitClosed_le x))
      · exact Or.inr (le_antisymm hy0 (zeroUnitClosed_le y))
    have h1 : ∀ x ∈ X, ∀ y ∈ Y, x = oneUnitClosed ∨ y = oneUnitClosed := by
      intro x hx y hy
      rcases orderBetweenness_iff.mp (hmem oneUnitClosed x y hx hy) with ⟨_, h1y⟩ | ⟨_, h1x⟩
      · exact Or.inr (le_antisymm (le_oneUnitClosed y) h1y)
      · exact Or.inl (le_antisymm (le_oneUnitClosed x) h1x)
    obtain ⟨x₀, hx₀⟩ := hX
    obtain ⟨y₀, hy₀⟩ := hY
    rcases h0 x₀ hx₀ y₀ hy₀ with rfl | rfl
    · have hy₀1 : y₀ = oneUnitClosed :=
        (h1 zeroUnitClosed hx₀ y₀ hy₀).resolve_left zeroUnitClosed_ne_oneUnitClosed
      subst hy₀1
      refine Or.inl ⟨Set.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun x hx ↦ ?_⟩,
        Set.eq_singleton_iff_unique_mem.mpr ⟨hy₀, fun y hy ↦ ?_⟩⟩
      · exact (h0 x hx oneUnitClosed hy₀).resolve_right zeroUnitClosed_ne_oneUnitClosed.symm
      · exact (h1 zeroUnitClosed hx₀ y hy).resolve_left zeroUnitClosed_ne_oneUnitClosed
    · have hx₀1 : x₀ = oneUnitClosed :=
        (h1 x₀ hx₀ zeroUnitClosed hy₀).resolve_right zeroUnitClosed_ne_oneUnitClosed
      subst hx₀1
      refine Or.inr ⟨Set.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun x hx ↦ ?_⟩,
        Set.eq_singleton_iff_unique_mem.mpr ⟨hy₀, fun y hy ↦ ?_⟩⟩
      · exact (h1 x hx zeroUnitClosed hy₀).resolve_right zeroUnitClosed_ne_oneUnitClosed
      · exact (h0 oneUnitClosed hx₀ y hy).resolve_left zeroUnitClosed_ne_oneUnitClosed.symm
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ex611_suff_endpoints
    · ext u
      simp only [mem_suffBetw_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, forall_eq,
        orderBetweenness_iff]
      exact Or.inr ⟨zeroUnitClosed_le u, le_oneUnitClosed u⟩

/-- Unordered-pair formulation: for nonempty `X, Y ⊆ [0, 1]`,
`suffBetw (orderBetweenness UnitClosed) X Y = Set.univ` iff `{X, Y} = {{0}, {1}}`. -/
theorem ex611_unitClosed_suff_eq_univ_pair_iff {X Y : Set UnitClosed}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    suffBetw (orderBetweenness UnitClosed) X Y = Set.univ ↔
      ({X, Y} : Set (Set UnitClosed)) = {{zeroUnitClosed}, {oneUnitClosed}} := by
  rw [ex611_unitClosed_suff_eq_univ_iff hX hY]
  have hne : ({zeroUnitClosed} : Set UnitClosed) ≠ {oneUnitClosed} :=
    fun h ↦ zeroUnitClosed_ne_oneUnitClosed (Set.singleton_eq_singleton_iff.mp h)
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Set.pair_comm _ _
  · intro hpair
    have hXmem : X ∈ ({{zeroUnitClosed}, {oneUnitClosed}} : Set (Set UnitClosed)) :=
      hpair ▸ Set.mem_insert X {Y}
    have hYmem : Y ∈ ({{zeroUnitClosed}, {oneUnitClosed}} : Set (Set UnitClosed)) :=
      hpair ▸ Set.mem_insert_of_mem X (Set.mem_singleton Y)
    rcases hXmem with rfl | hX1
    · rcases hYmem with hY0 | hY1
      · exfalso
        have h1mem : ({oneUnitClosed} : Set UnitClosed) ∈
            ({{zeroUnitClosed}, Y} : Set (Set UnitClosed)) := by
          rw [hpair]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        rcases h1mem with h10 | h1Y
        · exact hne h10.symm
        · exact hne (hY0.symm.trans (Set.mem_singleton_iff.mp h1Y).symm)
      · exact Or.inl ⟨rfl, Set.mem_singleton_iff.mp hY1⟩
    · rw [Set.mem_singleton_iff] at hX1
      subst hX1
      rcases hYmem with rfl | hY1
      · exact Or.inr ⟨rfl, rfl⟩
      · exfalso
        rw [Set.mem_singleton_iff] at hY1
        subst hY1
        have h0mem : ({zeroUnitClosed} : Set UnitClosed) ∈
            ({{oneUnitClosed}, {oneUnitClosed}} : Set (Set UnitClosed)) := by
          rw [hpair]; exact Set.mem_insert _ _
        rcases h0mem with h01 | h01
        · exact hne h01
        · exact hne (Set.mem_singleton_iff.mp h01)

/-- Full preimage of `Set.univ` under `suffBetw (orderBetweenness UnitClosed)` across all pairs
`(X, Y)` (including empty arguments). -/
theorem ex611_unitClosed_preimage_univ :
    {p : Set UnitClosed × Set UnitClosed |
        suffBetw (orderBetweenness UnitClosed) p.1 p.2 = Set.univ} =
      (({∅} : Set (Set UnitClosed)) ×ˢ Set.univ) ∪
        (Set.univ ×ˢ ({∅} : Set (Set UnitClosed))) ∪
        {({zeroUnitClosed}, {oneUnitClosed}), ({oneUnitClosed}, {zeroUnitClosed})} := by
  ext ⟨X, Y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
    and_true, true_and, Set.mem_insert_iff, Prod.mk.injEq]
  by_cases hX : X = ∅
  · subst hX
    have hsuff : suffBetw (orderBetweenness UnitClosed) ∅ Y = Set.univ := by ext; simp
    simp [hsuff]
  · by_cases hY : Y = ∅
    · subst hY
      have hsuff : suffBetw (orderBetweenness UnitClosed) X ∅ = Set.univ := by ext; simp
      simp [hsuff, hX]
    · have hXne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr hX
      have hYne : Y.Nonempty := Set.nonempty_iff_ne_empty.mpr hY
      rw [ex611_unitClosed_suff_eq_univ_iff hXne hYne]
      simp [hX, hY]

/-- `orderBetweenness UnitHalfOpen` on `[0, 1)` is a strong betweenness relation. -/
theorem isStrongBetweennessRel_unitHalfOpen :
    IsStrongBetweennessRel (orderBetweenness UnitHalfOpen) :=
  isStrongBetweennessRel_orderBetweenness UnitHalfOpen

/-- `orderBetweenness UnitHalfOpen` on `[0, 1)` is a betweenness relation. -/
theorem isBetweennessRel_unitHalfOpen : IsBetweennessRel (orderBetweenness UnitHalfOpen) :=
  prop_B_from_poset UnitHalfOpen

/-- The full complex PS-algebra of `(UnitHalfOpen, orderBetweenness UnitHalfOpen)` is a
betweenness algebra. -/
theorem isBetweennessAlgebra_fullComplexPS_unitHalfOpen :
    IsBetweennessAlgebra (fullComplexPS (orderBetweenness UnitHalfOpen)) :=
  th_full_complex_is_BTA isBetweennessRel_unitHalfOpen

/-- On `[0, 1)`, `suffBetw (orderBetweenness UnitHalfOpen) X Y = Set.univ` holds only when `X = ∅`
or `Y = ∅`. -/
theorem ex611_unitHalfOpen_preimage_univ :
    {p : Set UnitHalfOpen × Set UnitHalfOpen |
        suffBetw (orderBetweenness UnitHalfOpen) p.1 p.2 = Set.univ} =
      (({∅} : Set (Set UnitHalfOpen)) ×ˢ Set.univ) ∪
        (Set.univ ×ˢ ({∅} : Set (Set UnitHalfOpen))) := by
  ext ⟨X, Y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
    and_true, true_and]
  refine ⟨fun hsuff ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hnot
    let m : ℝ := (max x.1 y.1 + 1) / 2
    have hm_eq : m = (max x.1 y.1 + 1) / 2 := rfl
    have hm0 : 0 ≤ m := by
      have hx0 : (0 : ℝ) ≤ x.1 := x.2.1
      have hmax0 : (0 : ℝ) ≤ max x.1 y.1 := hx0.trans (le_max_left x.1 y.1)
      linarith [hm_eq]
    have hm1 : m < 1 := by
      have hmax1 : max x.1 y.1 < 1 := max_lt x.2.2 y.2.2
      linarith [hm_eq]
    let u : UnitHalfOpen := ⟨m, ⟨hm0, hm1⟩⟩
    have hxu : x < u := by
      change x.1 < m
      have hmax1 : max x.1 y.1 < 1 := max_lt x.2.2 y.2.2
      have hxl : x.1 ≤ max x.1 y.1 := le_max_left x.1 y.1
      linarith [hm_eq]
    have hyu : y < u := by
      change y.1 < m
      have hmax1 : max x.1 y.1 < 1 := max_lt x.2.2 y.2.2
      have hyl : y.1 ≤ max x.1 y.1 := le_max_right x.1 y.1
      linarith [hm_eq]
    have hbetw : orderBetweenness UnitHalfOpen x u y :=
      mem_suffBetw_iff.mp (hsuff ▸ Set.mem_univ u) x hx y hy
    rcases orderBetweenness_iff.mp hbetw with ⟨_, huy⟩ | ⟨_, hux⟩
    · exact (not_le_of_gt hyu) huy
    · exact (not_le_of_gt hxu) hux
  · rcases h with rfl | rfl <;> ext u <;> simp

/-- The full complex algebra `Set UnitHalfOpen` of `[0, 1)` has uncountably many atoms. -/
theorem ex611_unitHalfOpen_uncountable_atoms :
    ¬ ({A : Set UnitHalfOpen | IsAtom A}).Countable := by
  intro hcount
  let f : UnitHalfOpen → Set UnitHalfOpen := fun u ↦ {u}
  have hrange : Set.range f ⊆ {A : Set UnitHalfOpen | IsAtom A} := by
    rintro _ ⟨u, rfl⟩
    exact Set.isAtom_singleton u
  have hinj : Function.Injective f := fun _ _ h ↦ Set.singleton_eq_singleton_iff.mp h
  have hcr : Countable (Set.range f) := (hcount.mono hrange).to_subtype
  have hcu : Countable UnitHalfOpen :=
    @Countable.of_equiv _ _ hcr (Equiv.ofInjective f hinj).symm
  have hle : Cardinal.mk UnitHalfOpen ≤ Cardinal.aleph0 := @Cardinal.mk_le_aleph0 _ hcu
  have hcont : Cardinal.mk UnitHalfOpen = Cardinal.continuum :=
    Cardinal.mk_Ico_real (by norm_num : (0 : ℝ) < 1)
  rw [hcont] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

end RealUnitIntervals

/-! ### Natural numbers `(ℕ, orderBetweenness ℕ)` and non-MIA full complex algebra -/

section NaturalNumbersExample

/-- `orderBetweenness ℕ` is a strong betweenness relation. -/
theorem isStrongBetweennessRel_nat : IsStrongBetweennessRel (orderBetweenness ℕ) :=
  isStrongBetweennessRel_orderBetweenness ℕ

/-- `orderBetweenness ℕ` is a betweenness relation. -/
theorem isBetweennessRel_nat : IsBetweennessRel (orderBetweenness ℕ) :=
  prop_B_from_poset ℕ

/-- The full complex PS-algebra `fullComplexPS (orderBetweenness ℕ)` is a betweenness algebra. -/
theorem isBetweennessAlgebra_fullComplexPS_nat :
    IsBetweennessAlgebra (fullComplexPS (orderBetweenness ℕ)) :=
  th_full_complex_is_BTA isBetweennessRel_nat

private lemma infinite_nat_exists_ge {X : Set ℕ} (hX : X.Infinite) (n : ℕ) :
    ∃ k ∈ X, n ≤ k := by
  by_contra hall
  push Not at hall
  have hsub : X ⊆ Set.Iio n := fun k hk ↦ hall k hk
  exact hX ((Set.finite_Iio n).subset hsub)

/-- Every pair of infinite subsets `X, Y ⊆ ℕ` is jointly cofinal in `(ℕ, ≤)`. -/
theorem ex86_infinite_cofinal {X Y : Set ℕ} (hX : X.Infinite) (hY : Y.Infinite) (n : ℕ) :
    (∃ k ∈ X, n ≤ k) ∧ (∃ m ∈ Y, n ≤ m) :=
  ⟨infinite_nat_exists_ge hX n, infinite_nat_exists_ge hY n⟩

/-- For infinite subsets `X, Y ⊆ ℕ`, `n ∈ possBetw (orderBetweenness ℕ) X Y` holds if and only if
`sInf X ≤ n` or `sInf Y ≤ n`. -/
theorem ex86_mem_possBetw_infinite_iff {X Y : Set ℕ} (hX : X.Infinite) (hY : Y.Infinite)
    (n : ℕ) :
    n ∈ possBetw (orderBetweenness ℕ) X Y ↔ sInf X ≤ n ∨ sInf Y ≤ n := by
  rw [mem_possBetw_iff]
  refine ⟨fun ⟨x, hx, y, hy, hB⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases orderBetweenness_iff.mp hB with ⟨hxn, _⟩ | ⟨hyn, _⟩
    · exact Or.inl ((Nat.sInf_le hx).trans hxn)
    · exact Or.inr ((Nat.sInf_le hy).trans hyn)
  · rcases h with hx | hy
    · obtain ⟨y, hyY, hny⟩ := infinite_nat_exists_ge hY n
      exact ⟨sInf X, Nat.sInf_mem hX.nonempty, y, hyY,
        orderBetweenness_iff.mpr (Or.inl ⟨hx, hny⟩)⟩
    · obtain ⟨x, hxX, hnx⟩ := infinite_nat_exists_ge hX n
      exact ⟨x, hxX, sInf Y, Nat.sInf_mem hY.nonempty,
        orderBetweenness_iff.mpr (Or.inr ⟨hy, hnx⟩)⟩

/-- For infinite subsets `X, Y ⊆ ℕ`, `possBetw (orderBetweenness ℕ) X Y` is the principal upset
`{n : ℕ | sInf (X ∪ Y) ≤ n}` generated by `min(X ∪ Y)`. -/
theorem ex86_possBetw_infinite {X Y : Set ℕ} (hX : X.Infinite) (hY : Y.Infinite) :
    possBetw (orderBetweenness ℕ) X Y = {n : ℕ | sInf (X ∪ Y) ≤ n} := by
  ext n
  rw [ex86_mem_possBetw_infinite_iff hX hY n, Set.mem_ofPred_eq]
  have hXY : (X ∪ Y).Nonempty := (hX.mono Set.subset_union_left).nonempty
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hx | hy
    · exact (Nat.sInf_le (Set.mem_union_left Y (Nat.sInf_mem hX.nonempty))).trans hx
    · exact (Nat.sInf_le (Set.mem_union_right X (Nat.sInf_mem hY.nonempty))).trans hy
  · rcases Nat.sInf_mem hXY with hmX | hmY
    · exact Or.inl ((Nat.sInf_le hmX).trans h)
    · exact Or.inr ((Nat.sInf_le hmY).trans h)

/-- For infinite subsets `X, Y ⊆ ℕ`, `possBetw (orderBetweenness ℕ) X Y` is cofinite. -/
theorem ex86_possBetw_cofinite {X Y : Set ℕ} (hX : X.Infinite) (hY : Y.Infinite) :
    (possBetw (orderBetweenness ℕ) X Y)ᶜ.Finite := by
  rw [ex86_possBetw_infinite hX hY]
  refine (Set.finite_Iio (sInf (X ∪ Y))).subset fun n hn ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn
  exact hn

/-- For infinite subsets `X, Y ⊆ ℕ`, `suffBetw (orderBetweenness ℕ) X Y = ∅`. -/
theorem ex86_suffBetw_infinite {X Y : Set ℕ} (hX : X.Infinite) (hY : Y.Infinite) :
    suffBetw (orderBetweenness ℕ) X Y = ∅ := by
  ext k
  simp only [mem_suffBetw_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  obtain ⟨n, hnX, hkn⟩ := infinite_nat_exists_ge hX (k + 1)
  obtain ⟨m, hmY, hkm⟩ := infinite_nat_exists_ge hY (k + 1)
  refine ⟨n, hnX, m, hmY, ?_⟩
  rw [orderBetweenness_iff]
  omega

/-- On `StoneSpectrum (Set ℕ)`, the canonical possibility relation
`canonQ (fullComplexPS (orderBetweenness ℕ))` is universal on triples of free ultrafilters. -/
theorem ex86_canonQ_free {U₁ U U₂ : StoneSpectrum (Set ℕ)}
    (h₁ : IsFreeSetUltrafilter U₁) (hU : IsFreeSetUltrafilter U) (h₂ : IsFreeSetUltrafilter U₂) :
    canonQ (fullComplexPS (orderBetweenness ℕ)) U₁ U U₂ := by
  rw [canonQ_iff]
  intro X hX Y hY
  rw [fullComplexPS_poss]
  exact hU.cofinite_mem (ex86_possBetw_cofinite (h₁.infinite_of_mem hX) (h₂.infinite_of_mem hY))

/-- On `StoneSpectrum (Set ℕ)`, `canonS (fullComplexPS (orderBetweenness ℕ)) U₁ U U₂` never holds
when `U₁` and `U₂` are free ultrafilters. -/
theorem ex86_not_canonS_free {U₁ U U₂ : StoneSpectrum (Set ℕ)}
    (h₁ : IsFreeSetUltrafilter U₁) (h₂ : IsFreeSetUltrafilter U₂) :
    ¬ canonS (fullComplexPS (orderBetweenness ℕ)) U₁ U U₂ := by
  rw [canonS_iff]
  rintro ⟨X, hX, Y, hY, hsuff⟩
  rw [fullComplexPS_suff,
    ex86_suffBetw_infinite (h₁.infinite_of_mem hX) (h₂.infinite_of_mem hY)] at hsuff
  exact U.bot_notMem hsuff

/-- The canonical possibility and sufficiency relations of `fullComplexPS (orderBetweenness ℕ)`
are distinct. -/
theorem ex86_canonQ_ne_canonS :
    canonQ (fullComplexPS (orderBetweenness ℕ)) ≠
      canonS (fullComplexPS (orderBetweenness ℕ)) := by
  obtain ⟨U, hU⟩ := exists_isFreeSetUltrafilter ℕ
  intro hEq
  have hQ : canonQ (fullComplexPS (orderBetweenness ℕ)) U U U := ex86_canonQ_free hU hU hU
  have hS : canonS (fullComplexPS (orderBetweenness ℕ)) U U U := hEq ▸ hQ
  exact ex86_not_canonS_free hU hU hS

/-- `fullComplexPS (orderBetweenness ℕ)` is an infinite full complex betweenness algebra that is
not a binary mixed algebra. -/
theorem ex_notMIA : ¬ IsBinaryMIA (fullComplexPS (orderBetweenness ℕ)) := by
  rw [isBinaryMIA_iff]
  exact ex86_canonQ_ne_canonS

/-- Cluster-at-infinity property on `(ℕ, orderBetweenness ℕ)`: for all `m ≤ n` in `ℕ` and every
free ultrafilter `U : StoneSpectrum (Set ℕ)`, `canonQ` relates
`(principalPoint m, principalPoint n, U)`. -/
theorem ex86_canonQ_principal_free {m n : ℕ} (hmn : m ≤ n) {U : StoneSpectrum (Set ℕ)}
    (hU : IsFreeSetUltrafilter U) :
    canonQ (fullComplexPS (orderBetweenness ℕ))
      (StoneSpectrum.principalPoint m) (StoneSpectrum.principalPoint n) U := by
  rw [canonQ_iff]
  intro X hX Y hY
  rw [StoneSpectrum.mem_principalPoint_iff] at hX ⊢
  rw [fullComplexPS_poss, mem_possBetw_iff]
  obtain ⟨k, hkY, hnk⟩ := infinite_nat_exists_ge (hU.infinite_of_mem hY) n
  exact ⟨m, hX, k, hkY, orderBetweenness_iff.mpr (Or.inl ⟨hmn, hnk⟩)⟩

end NaturalNumbersExample

/-! ### Integers `(ℤ, orderBetweenness ℤ)`, parity subalgebra, and principal middle slot -/

section IntegersExample

/-- Set of even integers `E ⊆ ℤ`. -/
def evenIntSet : Set ℤ := {z : ℤ | Even z}

lemma evenIntSet_def : evenIntSet = {z : ℤ | Even z} := Eq.refl _

@[simp, grind =] theorem mem_evenIntSet_iff {z : ℤ} : z ∈ evenIntSet ↔ Even z := Iff.rfl

/-- Set of odd integers `O ⊆ ℤ`. -/
def oddIntSet : Set ℤ := {z : ℤ | Odd z}

lemma oddIntSet_def : oddIntSet = {z : ℤ | Odd z} := Eq.refl _

@[simp, grind =] theorem mem_oddIntSet_iff {z : ℤ} : z ∈ oddIntSet ↔ Odd z := Iff.rfl

/-- The full complex PS-algebra `fullComplexPS (orderBetweenness ℤ)` is a strong betweenness
algebra. -/
theorem isStrongBetweennessAlgebra_fullComplexPS_int :
    IsStrongBetweennessAlgebra (fullComplexPS (orderBetweenness ℤ)) :=
  th_full_complex_is_strong_BTA isStrongBetweennessRel_int

/-- The full complex PS-algebra `fullComplexPS (orderBetweenness ℤ)` is a betweenness algebra. -/
theorem isBetweennessAlgebra_fullComplexPS_int :
    IsBetweennessAlgebra (fullComplexPS (orderBetweenness ℤ)) :=
  th_full_complex_is_BTA isBetweennessRel_int

private lemma evenIntSet_compl : evenIntSetᶜ = oddIntSet := by
  ext z
  simp [Int.not_even_iff_odd]

private lemma oddIntSet_compl : oddIntSetᶜ = evenIntSet := by
  ext z
  simp [Int.not_odd_iff_even]

private lemma evenIntSet_union_oddIntSet : evenIntSet ∪ oddIntSet = Set.univ := by
  ext z
  simp [Int.even_or_odd z]

private lemma evenIntSet_inter_oddIntSet : evenIntSet ∩ oddIntSet = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, mem_evenIntSet_iff, mem_oddIntSet_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  exact fun he ho ↦ Int.not_odd_iff_even.mpr he ho

private lemma exists_even_and_odd_bounds (x : ℤ) :
    (∃ a ∈ evenIntSet, a ≤ x) ∧ (∃ b ∈ evenIntSet, x < b) ∧
      (∃ c ∈ oddIntSet, c ≤ x) ∧ (∃ d ∈ oddIntSet, x < d) := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨⟨k + k, ⟨k, rfl⟩, le_rfl⟩,
      ⟨(k + 1) + (k + 1), ⟨k + 1, rfl⟩, by omega⟩,
      ⟨2 * (k - 1) + 1, ⟨k - 1, rfl⟩, by omega⟩,
      ⟨2 * k + 1, ⟨k, rfl⟩, by omega⟩⟩
  · refine ⟨⟨k + k, ⟨k, rfl⟩, by omega⟩,
      ⟨(k + 1) + (k + 1), ⟨k + 1, rfl⟩, by omega⟩,
      ⟨2 * k + 1, ⟨k, rfl⟩, le_rfl⟩,
      ⟨2 * (k + 1) + 1, ⟨k + 1, rfl⟩, by omega⟩⟩

private lemma possBetw_int_eq_univ_of_unbounded {P Q : Set ℤ}
    (hP_lo : ∀ x : ℤ, ∃ a ∈ P, a ≤ x) (hQ_hi : ∀ x : ℤ, ∃ b ∈ Q, x ≤ b) :
    possBetw (orderBetweenness ℤ) P Q = Set.univ := by
  ext x
  simp only [mem_possBetw_iff, Set.mem_univ, iff_true, orderBetweenness_iff]
  obtain ⟨a, haP, hax⟩ := hP_lo x
  obtain ⟨b, hbQ, hxb⟩ := hQ_hi x
  exact ⟨a, haP, b, hbQ, Or.inl ⟨hax, hxb⟩⟩

private lemma suffBetw_int_eq_empty_of_strict_upper {P Q : Set ℤ}
    (hP_gt : ∀ x : ℤ, ∃ a ∈ P, x < a) (hQ_gt : ∀ x : ℤ, ∃ b ∈ Q, x < b) :
    suffBetw (orderBetweenness ℤ) P Q = ∅ := by
  ext x
  simp only [mem_suffBetw_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  obtain ⟨a, haP, hxa⟩ := hP_gt x
  obtain ⟨b, hbQ, hxb⟩ := hQ_gt x
  refine ⟨a, haP, b, hbQ, ?_⟩
  rw [orderBetweenness_iff]
  omega

/-- On `(ℤ, orderBetweenness ℤ)`, `possBetw` sends `evenIntSet` and `evenIntSet` to `Set.univ`. -/
theorem ex88_possBetw_even_even :
    possBetw (orderBetweenness ℤ) evenIntSet evenIntSet = Set.univ :=
  possBetw_int_eq_univ_of_unbounded
    (fun x ↦ (exists_even_and_odd_bounds x).1)
    (fun x ↦ let ⟨b, hb, hxb⟩ := (exists_even_and_odd_bounds x).2.1; ⟨b, hb, hxb.le⟩)

/-- On `(ℤ, orderBetweenness ℤ)`, `possBetw` sends `evenIntSet` and `oddIntSet` to `Set.univ`. -/
theorem ex88_possBetw_even_odd :
    possBetw (orderBetweenness ℤ) evenIntSet oddIntSet = Set.univ :=
  possBetw_int_eq_univ_of_unbounded
    (fun x ↦ (exists_even_and_odd_bounds x).1)
    (fun x ↦ let ⟨d, hd, hxd⟩ := (exists_even_and_odd_bounds x).2.2.2; ⟨d, hd, hxd.le⟩)

/-- On `(ℤ, orderBetweenness ℤ)`, `possBetw` sends `oddIntSet` and `evenIntSet` to `Set.univ`. -/
theorem ex88_possBetw_odd_even :
    possBetw (orderBetweenness ℤ) oddIntSet evenIntSet = Set.univ :=
  possBetw_int_eq_univ_of_unbounded
    (fun x ↦ (exists_even_and_odd_bounds x).2.2.1)
    (fun x ↦ let ⟨b, hb, hxb⟩ := (exists_even_and_odd_bounds x).2.1; ⟨b, hb, hxb.le⟩)

/-- On `(ℤ, orderBetweenness ℤ)`, `possBetw` sends `oddIntSet` and `oddIntSet` to `Set.univ`. -/
theorem ex88_possBetw_odd_odd :
    possBetw (orderBetweenness ℤ) oddIntSet oddIntSet = Set.univ :=
  possBetw_int_eq_univ_of_unbounded
    (fun x ↦ (exists_even_and_odd_bounds x).2.2.1)
    (fun x ↦ let ⟨d, hd, hxd⟩ := (exists_even_and_odd_bounds x).2.2.2; ⟨d, hd, hxd.le⟩)

/-- Combined possibility table on `{evenIntSet, oddIntSet}` in `(ℤ, orderBetweenness ℤ)`. -/
theorem ex88_possBetw_parity :
    possBetw (orderBetweenness ℤ) evenIntSet evenIntSet = Set.univ ∧
      possBetw (orderBetweenness ℤ) evenIntSet oddIntSet = Set.univ ∧
      possBetw (orderBetweenness ℤ) oddIntSet evenIntSet = Set.univ ∧
      possBetw (orderBetweenness ℤ) oddIntSet oddIntSet = Set.univ :=
  ⟨ex88_possBetw_even_even, ex88_possBetw_even_odd, ex88_possBetw_odd_even,
    ex88_possBetw_odd_odd⟩

/-- On `(ℤ, orderBetweenness ℤ)`, `suffBetw` sends `evenIntSet` and `evenIntSet` to `∅`. -/
theorem ex88_suffBetw_even_even :
    suffBetw (orderBetweenness ℤ) evenIntSet evenIntSet = ∅ :=
  suffBetw_int_eq_empty_of_strict_upper
    (fun x ↦ (exists_even_and_odd_bounds x).2.1)
    (fun x ↦ (exists_even_and_odd_bounds x).2.1)

/-- On `(ℤ, orderBetweenness ℤ)`, `suffBetw` sends `evenIntSet` and `oddIntSet` to `∅`. -/
theorem ex88_suffBetw_even_odd :
    suffBetw (orderBetweenness ℤ) evenIntSet oddIntSet = ∅ :=
  suffBetw_int_eq_empty_of_strict_upper
    (fun x ↦ (exists_even_and_odd_bounds x).2.1)
    (fun x ↦ (exists_even_and_odd_bounds x).2.2.2)

/-- On `(ℤ, orderBetweenness ℤ)`, `suffBetw` sends `oddIntSet` and `evenIntSet` to `∅`. -/
theorem ex88_suffBetw_odd_even :
    suffBetw (orderBetweenness ℤ) oddIntSet evenIntSet = ∅ :=
  suffBetw_int_eq_empty_of_strict_upper
    (fun x ↦ (exists_even_and_odd_bounds x).2.2.2)
    (fun x ↦ (exists_even_and_odd_bounds x).2.1)

/-- On `(ℤ, orderBetweenness ℤ)`, `suffBetw` sends `oddIntSet` and `oddIntSet` to `∅`. -/
theorem ex88_suffBetw_odd_odd :
    suffBetw (orderBetweenness ℤ) oddIntSet oddIntSet = ∅ :=
  suffBetw_int_eq_empty_of_strict_upper
    (fun x ↦ (exists_even_and_odd_bounds x).2.2.2)
    (fun x ↦ (exists_even_and_odd_bounds x).2.2.2)

/-- Combined sufficiency table on `{evenIntSet, oddIntSet}` in `(ℤ, orderBetweenness ℤ)`. -/
theorem ex88_suffBetw_parity :
    suffBetw (orderBetweenness ℤ) evenIntSet evenIntSet = ∅ ∧
      suffBetw (orderBetweenness ℤ) evenIntSet oddIntSet = ∅ ∧
      suffBetw (orderBetweenness ℤ) oddIntSet evenIntSet = ∅ ∧
      suffBetw (orderBetweenness ℤ) oddIntSet oddIntSet = ∅ :=
  ⟨ex88_suffBetw_even_even, ex88_suffBetw_even_odd, ex88_suffBetw_odd_even,
    ex88_suffBetw_odd_odd⟩

private def ex88ParityCarrier : Set (Set ℤ) :=
  {∅, evenIntSet, oddIntSet, Set.univ}

private lemma mem_ex88ParityCarrier_iff {X : Set ℤ} :
    X ∈ ex88ParityCarrier ↔ X = ∅ ∨ X = evenIntSet ∨ X = oddIntSet ∨ X = Set.univ := by
  simp [ex88ParityCarrier]

/-- Four-element parity PS-subalgebra `{∅, E, O, ℤ}` of `fullComplexPS (orderBetweenness ℤ)`. -/
def ex88ParitySubalgebra : PSSubalgebra (fullComplexPS (orderBetweenness ℤ)) where
  carrier := ex88ParityCarrier
  bot_mem' := mem_ex88ParityCarrier_iff.mpr (Or.inl rfl)
  compl_mem' := by
    intro X hX
    rcases mem_ex88ParityCarrier_iff.mp hX with rfl | rfl | rfl | rfl
    · exact mem_ex88ParityCarrier_iff.mpr (Or.inr (Or.inr (Or.inr Set.compl_empty)))
    · exact mem_ex88ParityCarrier_iff.mpr (Or.inr (Or.inr (Or.inl evenIntSet_compl)))
    · exact mem_ex88ParityCarrier_iff.mpr (Or.inr (Or.inl oddIntSet_compl))
    · exact mem_ex88ParityCarrier_iff.mpr (Or.inl Set.compl_univ)
  supClosed' := by
    intro X hX Y hY
    rcases mem_ex88ParityCarrier_iff.mp hX with rfl | rfl | rfl | rfl <;>
      rcases mem_ex88ParityCarrier_iff.mp hY with rfl | rfl | rfl | rfl <;>
      rw [mem_ex88ParityCarrier_iff]
    · exact Or.inl (Set.empty_union ∅)
    · exact Or.inr (Or.inl (Set.empty_union _))
    · exact Or.inr (Or.inr (Or.inl (Set.empty_union _)))
    · exact Or.inr (Or.inr (Or.inr (Set.empty_union _)))
    · exact Or.inr (Or.inl (Set.union_empty _))
    · exact Or.inr (Or.inl (Set.union_self _))
    · exact Or.inr (Or.inr (Or.inr evenIntSet_union_oddIntSet))
    · exact Or.inr (Or.inr (Or.inr (Set.union_univ _)))
    · exact Or.inr (Or.inr (Or.inl (Set.union_empty _)))
    · exact Or.inr (Or.inr (Or.inr (Set.union_comm _ _ ▸ evenIntSet_union_oddIntSet)))
    · exact Or.inr (Or.inr (Or.inl (Set.union_self _)))
    · exact Or.inr (Or.inr (Or.inr (Set.union_univ _)))
    · exact Or.inr (Or.inr (Or.inr (Set.univ_union _)))
    · exact Or.inr (Or.inr (Or.inr (Set.univ_union _)))
    · exact Or.inr (Or.inr (Or.inr (Set.univ_union _)))
    · exact Or.inr (Or.inr (Or.inr (Set.univ_union _)))
  infClosed' := by
    intro X hX Y hY
    rcases mem_ex88ParityCarrier_iff.mp hX with rfl | rfl | rfl | rfl <;>
      rcases mem_ex88ParityCarrier_iff.mp hY with rfl | rfl | rfl | rfl <;>
      rw [mem_ex88ParityCarrier_iff]
    · exact Or.inl (Set.empty_inter ∅)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.inter_empty _)
    · exact Or.inr (Or.inl (Set.inter_self _))
    · exact Or.inl evenIntSet_inter_oddIntSet
    · exact Or.inr (Or.inl (Set.inter_univ _))
    · exact Or.inl (Set.inter_empty _)
    · exact Or.inl (Set.inter_comm _ _ ▸ evenIntSet_inter_oddIntSet)
    · exact Or.inr (Or.inr (Or.inl (Set.inter_self _)))
    · exact Or.inr (Or.inr (Or.inl (Set.inter_univ _)))
    · exact Or.inl (Set.univ_inter _)
    · exact Or.inr (Or.inl (Set.univ_inter _))
    · exact Or.inr (Or.inr (Or.inl (Set.univ_inter _)))
    · exact Or.inr (Or.inr (Or.inr (Set.univ_inter _)))
  poss_mem' := by
    intro X Y hX hY
    rw [fullComplexPS_poss, mem_ex88ParityCarrier_iff]
    have hPoss := isBinaryPossibilityOp_possBetw (orderBetweenness ℤ)
    by_cases hX0 : X = ∅
    · subst hX0
      exact Or.inl (hPoss.map_bot_left Y)
    · by_cases hY0 : Y = ∅
      · subst hY0
        exact Or.inl (hPoss.map_bot_right X)
      · have hsubX : evenIntSet ⊆ X ∨ oddIntSet ⊆ X := by
          rcases mem_ex88ParityCarrier_iff.mp hX with rfl | rfl | rfl | rfl
          · exact absurd rfl hX0
          · exact Or.inl Set.Subset.rfl
          · exact Or.inr Set.Subset.rfl
          · exact Or.inl (Set.subset_univ _)
        have hsubY : evenIntSet ⊆ Y ∨ oddIntSet ⊆ Y := by
          rcases mem_ex88ParityCarrier_iff.mp hY with rfl | rfl | rfl | rfl
          · exact absurd rfl hY0
          · exact Or.inl Set.Subset.rfl
          · exact Or.inr Set.Subset.rfl
          · exact Or.inl (Set.subset_univ _)
        refine Or.inr (Or.inr (Or.inr (Set.eq_univ_of_univ_subset ?_)))
        rcases hsubX with hXE | hXO <;> rcases hsubY with hYE | hYO
        · exact ex88_possBetw_even_even ▸ hPoss.mono hXE hYE
        · exact ex88_possBetw_even_odd ▸ hPoss.mono hXE hYO
        · exact ex88_possBetw_odd_even ▸ hPoss.mono hXO hYE
        · exact ex88_possBetw_odd_odd ▸ hPoss.mono hXO hYO
  suff_mem' := by
    intro X Y hX hY
    rw [fullComplexPS_suff, mem_ex88ParityCarrier_iff]
    have hSuff := isBinarySufficiencyOp_suffBetw (orderBetweenness ℤ)
    by_cases hX0 : X = ∅
    · subst hX0
      exact Or.inr (Or.inr (Or.inr (hSuff.map_bot_left Y)))
    · by_cases hY0 : Y = ∅
      · subst hY0
        exact Or.inr (Or.inr (Or.inr (hSuff.map_bot_right X)))
      · have hsubX : evenIntSet ⊆ X ∨ oddIntSet ⊆ X := by
          rcases mem_ex88ParityCarrier_iff.mp hX with rfl | rfl | rfl | rfl
          · exact absurd rfl hX0
          · exact Or.inl Set.Subset.rfl
          · exact Or.inr Set.Subset.rfl
          · exact Or.inl (Set.subset_univ _)
        have hsubY : evenIntSet ⊆ Y ∨ oddIntSet ⊆ Y := by
          rcases mem_ex88ParityCarrier_iff.mp hY with rfl | rfl | rfl | rfl
          · exact absurd rfl hY0
          · exact Or.inl Set.Subset.rfl
          · exact Or.inr Set.Subset.rfl
          · exact Or.inl (Set.subset_univ _)
        refine Or.inl (Set.subset_empty_iff.mp ?_)
        rcases hsubX with hXE | hXO <;> rcases hsubY with hYE | hYO
        · exact ex88_suffBetw_even_even ▸ hSuff.anti hXE hYE
        · exact ex88_suffBetw_even_odd ▸ hSuff.anti hXE hYO
        · exact ex88_suffBetw_odd_even ▸ hSuff.anti hXO hYE
        · exact ex88_suffBetw_odd_odd ▸ hSuff.anti hXO hYO

lemma coe_ex88ParitySubalgebra :
    (ex88ParitySubalgebra : Set (Set ℤ)) = {∅, evenIntSet, oddIntSet, Set.univ} := Eq.refl _

@[simp, grind =] theorem mem_ex88ParitySubalgebra_iff {X : Set ℤ} :
    X ∈ ex88ParitySubalgebra ↔ X = ∅ ∨ X = evenIntSet ∨ X = oddIntSet ∨ X = Set.univ :=
  mem_ex88ParityCarrier_iff

/-- `ex88ParitySubalgebra` has exact cardinality `4`. -/
theorem natCard_ex88ParitySubalgebra : Nat.card ex88ParitySubalgebra = 4 := by
  have h0E : (0 : ℤ) ∈ evenIntSet := ⟨0, rfl⟩
  have h1O : (1 : ℤ) ∈ oddIntSet := ⟨0, rfl⟩
  have h0notO : (0 : ℤ) ∉ oddIntSet := by
    rw [mem_oddIntSet_iff, Int.not_odd_iff_even]
    exact ⟨0, rfl⟩
  have h1notE : (1 : ℤ) ∉ evenIntSet := by
    rw [mem_evenIntSet_iff, Int.not_even_iff_odd]
    exact ⟨0, rfl⟩
  let f : Bool × Bool → ex88ParitySubalgebra
    | (false, false) => ⟨∅, by simp⟩
    | (true, false) => ⟨evenIntSet, by simp⟩
    | (false, true) => ⟨oddIntSet, by simp⟩
    | (true, true) => ⟨Set.univ, by simp⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hij ↦ ?_, fun ⟨X, hX⟩ ↦ ?_⟩
    · have hval : (f (a₁, b₁) : Set ℤ) = (f (a₂, b₂) : Set ℤ) := congrArg Subtype.val hij
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂
      · rfl
      · exfalso; change (∅ : Set ℤ) = oddIntSet at hval; rw [← hval] at h1O; exact h1O
      · exfalso; change (∅ : Set ℤ) = evenIntSet at hval; rw [← hval] at h0E; exact h0E
      · exfalso
        change (∅ : Set ℤ) = Set.univ at hval
        exact Set.notMem_empty (0 : ℤ) (hval.symm ▸ Set.mem_univ 0)
      · exfalso; change oddIntSet = ∅ at hval; rw [hval] at h1O; exact h1O
      · rfl
      · exfalso; change oddIntSet = evenIntSet at hval; rw [← hval] at h0E; exact h0notO h0E
      · exfalso
        change oddIntSet = Set.univ at hval
        exact h0notO (hval.symm ▸ Set.mem_univ 0)
      · exfalso; change evenIntSet = ∅ at hval; rw [hval] at h0E; exact h0E
      · exfalso; change evenIntSet = oddIntSet at hval; rw [hval] at h0E; exact h0notO h0E
      · rfl
      · exfalso
        change evenIntSet = Set.univ at hval
        exact h1notE (hval.symm ▸ Set.mem_univ 1)
      · exfalso
        change (Set.univ : Set ℤ) = ∅ at hval
        exact Set.notMem_empty (0 : ℤ) (hval ▸ Set.mem_univ 0)
      · exfalso
        change (Set.univ : Set ℤ) = oddIntSet at hval
        exact h0notO (hval ▸ Set.mem_univ 0)
      · exfalso
        change (Set.univ : Set ℤ) = evenIntSet at hval
        exact h1notE (hval ▸ Set.mem_univ 1)
      · rfl
    · rcases mem_ex88ParitySubalgebra_iff.mp hX with rfl | rfl | rfl | rfl
      · exact ⟨(false, false), rfl⟩
      · exact ⟨(true, false), rfl⟩
      · exact ⟨(false, true), rfl⟩
      · exact ⟨(true, true), rfl⟩
  rw [← Nat.card_eq_of_bijective f hbij]
  simp

/-- `ex88ParitySubalgebra.toPSAlgebra` is a strong betweenness algebra. -/
theorem isStrongBetweennessAlgebra_ex88ParitySubalgebra :
    IsStrongBetweennessAlgebra ex88ParitySubalgebra.toPSAlgebra :=
  ex88ParitySubalgebra.isStrongBetweennessAlgebra isStrongBetweennessAlgebra_fullComplexPS_int

/-- Contrast on the two-element universal 3-frame `(Bool, True)`: `suffBetw` sends every pair of
subsets `(X, Y)` to `Set.univ`. -/
theorem ex88_univBool_suffBetw (X Y : Set Bool) :
    suffBetw (fun _ _ _ : Bool ↦ True) X Y = Set.univ := by
  ext b
  simp

/-- In any linear order `L`, if `x₀ ∈ X` and `y₀ ∈ Y`, then `suffBetw (orderBetweenness L) X Y`
is contained in the closed interval `Set.Icc (min x₀ y₀) (max x₀ y₀)`. -/
theorem suffBetw_orderBetweenness_subset_Icc {L : Type*} [LinearOrder L]
    {X Y : Set L} {x₀ y₀ : L} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) :
    suffBetw (orderBetweenness L) X Y ⊆ Set.Icc (min x₀ y₀) (max x₀ y₀) := by
  intro u hu
  have hbetw : orderBetweenness L x₀ u y₀ := mem_suffBetw_iff.mp hu x₀ hx₀ y₀ hy₀
  rw [Set.mem_Icc]
  rcases orderBetweenness_iff.mp hbetw with ⟨hxu, huy⟩ | ⟨hyu, hux⟩
  · exact ⟨(min_le_left x₀ y₀).trans hxu, huy.trans (le_max_right x₀ y₀)⟩
  · exact ⟨(min_le_right x₀ y₀).trans hyu, hux.trans (le_max_left x₀ y₀)⟩

/-- In any locally finite linear order `L`, `suffBetw (orderBetweenness L) X Y` is finite for all
nonempty subsets `X, Y ⊆ L`. -/
theorem finite_suffBetw_orderBetweenness {L : Type*} [LinearOrder L] [LocallyFiniteOrder L]
    {X Y : Set L} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (suffBetw (orderBetweenness L) X Y).Finite := by
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨y₀, hy₀⟩ := hY
  exact (Set.finite_Icc (min x₀ y₀) (max x₀ y₀)).subset
    (suffBetw_orderBetweenness_subset_Icc hx₀ hy₀)

/-- For all nonempty subsets `X, Y ⊆ ℤ`, `suffBetw (orderBetweenness ℤ) X Y` is finite. -/
theorem ex88_finite_suffBetw {X Y : Set ℤ} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (suffBetw (orderBetweenness ℤ) X Y).Finite :=
  finite_suffBetw_orderBetweenness hX hY

/-- In any locally finite linear order `L`, whenever `canonS (fullComplexPS (orderBetweenness L))`
holds at `(U₁, U, U₂)`, the middle ultrafilter `U` is principal. -/
theorem canonS_imp_principal_of_locallyFiniteOrder {L : Type*} [LinearOrder L]
    [LocallyFiniteOrder L] {U₁ U U₂ : StoneSpectrum (Set L)}
    (hS : canonS (fullComplexPS (orderBetweenness L)) U₁ U U₂) :
    ∃ x : L, U = StoneSpectrum.principalPoint x := by
  obtain ⟨X, hX, Y, hY, hsuff⟩ := canonS_iff.mp hS
  rw [fullComplexPS_suff] at hsuff
  have hXne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by
    rw [h0] at hX; exact U₁.bot_notMem hX
  have hYne : Y.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by
    rw [h0] at hY; exact U₂.bot_notMem hY
  have hfin : (suffBetw (orderBetweenness L) X Y).Finite :=
    finite_suffBetw_orderBetweenness hXne hYne
  by_contra hall
  push Not at hall
  have hfree : IsFreeSetUltrafilter U :=
    isFreeSetUltrafilter_iff_forall_ne_principalPoint.mpr hall
  exact hfree.finite_notMem hfin hsuff

/-- On `(ℤ, orderBetweenness ℤ)`, if `canonS (fullComplexPS (orderBetweenness ℤ)) U₁ U U₂` holds,
then `U` is a principal ultrafilter `StoneSpectrum.principalPoint z` for some `z : ℤ`. -/
theorem ex88_canonS_imp_principal {U₁ U U₂ : StoneSpectrum (Set ℤ)}
    (hS : canonS (fullComplexPS (orderBetweenness ℤ)) U₁ U U₂) :
    ∃ z : ℤ, U = StoneSpectrum.principalPoint z :=
  canonS_imp_principal_of_locallyFiniteOrder hS

/-- On `(ℤ, orderBetweenness ℤ)`, `canonS (fullComplexPS (orderBetweenness ℤ)) U₁ U U₂` fails
whenever the middle ultrafilter `U` is free. -/
theorem ex88_not_canonS_of_free_middle {U₁ U U₂ : StoneSpectrum (Set ℤ)}
    (hU : IsFreeSetUltrafilter U) :
    ¬ canonS (fullComplexPS (orderBetweenness ℤ)) U₁ U U₂ := by
  intro hS
  obtain ⟨z, hz⟩ := ex88_canonS_imp_principal hS
  exact hU.ne_principalPoint z hz

/-- For every free ultrafilter `U : StoneSpectrum (Set ℤ)`, `canonQ` holds at `(U, U, U)` while
`canonS` fails at `(U, U, U)`. -/
theorem ex_Z_free_canonQ_not_canonS {U : StoneSpectrum (Set ℤ)} (hU : IsFreeSetUltrafilter U) :
    canonQ (fullComplexPS (orderBetweenness ℤ)) U U U ∧
      ¬ canonS (fullComplexPS (orderBetweenness ℤ)) U U U :=
  ⟨bt0_iff.mp (lem_cmp isBetweennessAlgebra_fullComplexPS_int).1 U,
    ex88_not_canonS_of_free_middle hU⟩

private def psEquivOfOrderIso {L M : Type*} [LE L] [LE M] (e : L ≃o M) :
    PSEquiv (fullComplexPS (orderBetweenness L)) (fullComplexPS (orderBetweenness M)) where
  toRelIso :=
    { toFun := fun X ↦ e.symm ⁻¹' X
      invFun := fun Y ↦ e ⁻¹' Y
      left_inv := fun X ↦ by ext x; simp
      right_inv := fun Y ↦ by ext y; simp
      map_rel_iff' := by
        intro X₁ X₂
        refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ h hy⟩
        have hmem : e x ∈ e.symm ⁻¹' X₁ := by simpa using hx
        simpa using h hmem }
  map_poss' X Y := by
    ext m
    change e.symm m ∈ (fullComplexPS (orderBetweenness L)).poss X Y ↔
      m ∈ (fullComplexPS (orderBetweenness M)).poss (e.symm ⁻¹' X) (e.symm ⁻¹' Y)
    rw [fullComplexPS_poss, fullComplexPS_poss, mem_possBetw_iff, mem_possBetw_iff]
    refine ⟨fun ⟨x, hx, y, hy, hB⟩ ↦ ⟨e x, by simpa using hx, e y, by simpa using hy, ?_⟩,
      fun ⟨x, hx, y, hy, hB⟩ ↦ ⟨e.symm x, hx, e.symm y, hy, ?_⟩⟩
    · rw [orderBetweenness_iff] at hB ⊢
      rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(e.le_iff_le.mpr h1).trans_eq (e.apply_symm_apply m),
          (e.apply_symm_apply m).symm.trans_le (e.le_iff_le.mpr h2)⟩
      · exact Or.inr ⟨(e.le_iff_le.mpr h1).trans_eq (e.apply_symm_apply m),
          (e.apply_symm_apply m).symm.trans_le (e.le_iff_le.mpr h2)⟩
    · rw [orderBetweenness_iff] at hB ⊢
      rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨e.symm.le_iff_le.mpr h1, e.symm.le_iff_le.mpr h2⟩
      · exact Or.inr ⟨e.symm.le_iff_le.mpr h1, e.symm.le_iff_le.mpr h2⟩
  map_suff' X Y := by
    ext m
    change e.symm m ∈ (fullComplexPS (orderBetweenness L)).suff X Y ↔
      m ∈ (fullComplexPS (orderBetweenness M)).suff (e.symm ⁻¹' X) (e.symm ⁻¹' Y)
    rw [fullComplexPS_suff, fullComplexPS_suff, mem_suffBetw_iff, mem_suffBetw_iff]
    refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
    · have hB := h (e.symm x) hx (e.symm y) hy
      rw [orderBetweenness_iff] at hB ⊢
      rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(e.apply_symm_apply x) ▸ (e.le_iff_le.mpr h1).trans_eq
            (e.apply_symm_apply m),
          (e.apply_symm_apply m).symm.trans_le ((e.le_iff_le.mpr h2).trans_eq
            (e.apply_symm_apply y))⟩
      · exact Or.inr ⟨(e.apply_symm_apply y) ▸ (e.le_iff_le.mpr h1).trans_eq
            (e.apply_symm_apply m),
          (e.apply_symm_apply m).symm.trans_le ((e.le_iff_le.mpr h2).trans_eq
            (e.apply_symm_apply x))⟩
    · have hB := h (e x) (by simpa using hx) (e y) (by simpa using hy)
      rw [orderBetweenness_iff] at hB ⊢
      rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨e.le_iff_le.mp (h1.trans_eq (e.apply_symm_apply m).symm),
          e.le_iff_le.mp ((e.apply_symm_apply m).trans_le h2)⟩
      · exact Or.inr ⟨e.le_iff_le.mp (h1.trans_eq (e.apply_symm_apply m).symm),
          e.le_iff_le.mp ((e.apply_symm_apply m).trans_le h2)⟩

/-- Order-type invariance for `ω* + ω`: any linear order `L` order-isomorphic to `ℤ` admits a
four-element parity-type PS-subalgebra in `fullComplexPS (orderBetweenness L)` and forces the
middle argument of `canonS (fullComplexPS (orderBetweenness L))` to be principal. -/
theorem ex88_omegaStar_add_omega {L : Type*} [LinearOrder L] (e : L ≃o ℤ) :
    (∃ S : PSSubalgebra (fullComplexPS (orderBetweenness L)), Nat.card S = 4) ∧
      (∀ U₁ U U₂ : StoneSpectrum (Set L),
        canonS (fullComplexPS (orderBetweenness L)) U₁ U U₂ →
          ∃ x : L, U = StoneSpectrum.principalPoint x) := by
  let E := psEquivOfOrderIso e.symm
  let φ : PSHom ex88ParitySubalgebra.toPSAlgebra (fullComplexPS (orderBetweenness L)) :=
    E.toPSHom.comp ex88ParitySubalgebra.subtypeHom
  have hφ : Function.Injective φ := by
    intro a b hab
    have hab' : E.toPSHom (ex88ParitySubalgebra.subtypeHom a) =
        E.toPSHom (ex88ParitySubalgebra.subtypeHom b) := by
      rw [← PSHom.comp_apply, ← PSHom.comp_apply]
      exact hab
    exact ex88ParitySubalgebra.subtypeHom_injective (E.toPSHom_injective hab')
  refine ⟨⟨PSSubalgebra.range φ, ?_⟩, fun U₁ U U₂ hS ↦ ?_⟩
  · have heq := (PSSubalgebra.equivRangeOfInjective φ hφ).toRelIso.toEquiv
    rw [← Nat.card_congr heq, natCard_ex88ParitySubalgebra]
  · obtain ⟨X, hX, Y, hY, hsuff⟩ := canonS_iff.mp hS
    rw [fullComplexPS_suff] at hsuff
    have hXne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by
      rw [h0] at hX; exact U₁.bot_notMem hX
    have hYne : Y.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by
      rw [h0] at hY; exact U₂.bot_notMem hY
    obtain ⟨x₀, hx₀⟩ := hXne
    obtain ⟨y₀, hy₀⟩ := hYne
    have hfinIcc : (Set.Icc (min x₀ y₀) (max x₀ y₀)).Finite := by
      have hpre : Set.Icc (min x₀ y₀) (max x₀ y₀) =
          e ⁻¹' Set.Icc (e (min x₀ y₀)) (e (max x₀ y₀)) := by
        ext u
        simp
      rw [hpre]
      exact (Set.finite_Icc _ _).preimage e.injective.injOn
    have hfin : (suffBetw (orderBetweenness L) X Y).Finite :=
      hfinIcc.subset (suffBetw_orderBetweenness_subset_Icc hx₀ hy₀)
    by_contra hall
    push Not at hall
    have hfree : IsFreeSetUltrafilter U :=
      isFreeSetUltrafilter_iff_forall_ne_principalPoint.mpr hall
    exact hfree.finite_notMem hfin hsuff

end IntegersExample

/-! ### Rationals `(ℚ, orderBetweenness ℚ)`, free ultrafilters in `canonS`, and Erratum 3 -/

section RationalsExample

/-- `orderBetweenness ℚ` is a strong betweenness relation. -/
theorem isStrongBetweennessRel_rat : IsStrongBetweennessRel (orderBetweenness ℚ) :=
  isStrongBetweennessRel_orderBetweenness ℚ

/-- `orderBetweenness ℚ` is a betweenness relation. -/
theorem isBetweennessRel_rat : IsBetweennessRel (orderBetweenness ℚ) :=
  prop_B_from_poset ℚ

/-- The full complex PS-algebra `fullComplexPS (orderBetweenness ℚ)` is a strong betweenness
algebra. -/
theorem isStrongBetweennessAlgebra_fullComplexPS_rat :
    IsStrongBetweennessAlgebra (fullComplexPS (orderBetweenness ℚ)) :=
  th_full_complex_is_strong_BTA isStrongBetweennessRel_rat

/-- On `(ℚ, orderBetweenness ℚ)`, the sufficiency operator sends `(-∞, 0)` and `(1, +∞)` to the
closed unit interval `[0, 1]`. -/
theorem ex89_suffBetw_Iio_Ioi :
    suffBetw (orderBetweenness ℚ) (Set.Iio (0 : ℚ)) (Set.Ioi (1 : ℚ)) = Set.Icc (0 : ℚ) 1 := by
  ext y
  rw [mem_suffBetw_iff, Set.mem_Icc]
  refine ⟨fun hy ↦ ⟨?_, ?_⟩, fun ⟨hy0, hy1⟩ x hx z hz ↦ ?_⟩
  · by_contra hlt
    have hy0 : y < 0 := not_le.mp hlt
    have hxmem : y / 2 ∈ Set.Iio (0 : ℚ) := by rw [Set.mem_Iio]; linarith
    have hzmem : (2 : ℚ) ∈ Set.Ioi (1 : ℚ) := by rw [Set.mem_Ioi]; norm_num
    rcases orderBetweenness_iff.mp (hy (y / 2) hxmem 2 hzmem) with ⟨hxy, _⟩ | ⟨hzy, _⟩ <;>
      linarith
  · by_contra hgt
    have hy1 : 1 < y := not_le.mp hgt
    have hxmem : (-1 : ℚ) ∈ Set.Iio (0 : ℚ) := by rw [Set.mem_Iio]; norm_num
    have hzmem : (1 + y) / 2 ∈ Set.Ioi (1 : ℚ) := by rw [Set.mem_Ioi]; linarith
    rcases orderBetweenness_iff.mp (hy (-1) hxmem ((1 + y) / 2) hzmem) with
      ⟨_, hyz⟩ | ⟨_, hyx⟩ <;> linarith
  · rw [Set.mem_Iio] at hx
    rw [Set.mem_Ioi] at hz
    exact orderBetweenness_iff.mpr (Or.inl ⟨hx.le.trans hy0, hy1.trans hz.le⟩)

/-- Every nonempty open rational interval `Set.Ioo a b` (`a < b`) is infinite. -/
theorem ex89_infinite_Ioo {a b : ℚ} (hab : a < b) : (Set.Ioo a b).Infinite := by
  let f : ℕ → ℚ := fun n ↦ a + (b - a) / ((n : ℚ) + 2)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hrange : Set.range f ⊆ Set.Ioo a b := by
    rintro _ ⟨n, rfl⟩
    have hn0 : (0 : ℚ) < (n : ℚ) + 2 := by positivity
    have hn1 : (1 : ℚ) < (n : ℚ) + 2 := by
      have hn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
      linarith
    rw [Set.mem_Ioo]
    refine ⟨?_, ?_⟩
    · have hpos : 0 < (b - a) / ((n : ℚ) + 2) := div_pos hba hn0
      linarith
    · have hlt : (b - a) / ((n : ℚ) + 2) < b - a := div_lt_self hba hn1
      linarith
  have hinj : Function.Injective f := by
    intro m n hmn
    have hdiv : (b - a) / ((m : ℚ) + 2) = (b - a) / ((n : ℚ) + 2) :=
      add_left_cancel hmn
    have hm0 : ((m : ℚ) + 2) ≠ 0 := by positivity
    have hn0 : ((n : ℚ) + 2) ≠ 0 := by positivity
    have hba_ne : b - a ≠ 0 := ne_of_gt hba
    have hinv : ((m : ℚ) + 2)⁻¹ = ((n : ℚ) + 2)⁻¹ :=
      mul_left_cancel₀ hba_ne (by simpa [div_eq_mul_inv] using hdiv)
    have hcast : (m : ℚ) + 2 = (n : ℚ) + 2 := inv_injective hinv
    exact Nat.cast_injective (add_right_cancel hcast)
  exact (Set.infinite_range_iff hinj).mpr inferInstance |>.mono hrange

/-- The rational intervals `(-∞, 0)`, `[0, 1]`, and `(1, +∞)` are all infinite. -/
theorem ex89_infinite_intervals :
    (Set.Iio (0 : ℚ)).Infinite ∧ (Set.Icc (0 : ℚ) 1).Infinite ∧ (Set.Ioi (1 : ℚ)).Infinite := by
  refine ⟨(ex89_infinite_Ioo (by norm_num : (-1 : ℚ) < 0)).mono Set.Ioo_subset_Iio_self,
    (ex89_infinite_Ioo (by norm_num : (0 : ℚ) < 1)).mono Set.Ioo_subset_Icc_self,
    (ex89_infinite_Ioo (by norm_num : (1 : ℚ) < 2)).mono Set.Ioo_subset_Ioi_self⟩

/-- For any ultrafilters `U_X, U_Y, U_Z : StoneSpectrum (Set ℚ)` containing `(-∞, 0)`, `[0, 1]`,
and `(1, +∞)` respectively, `canonS (fullComplexPS (orderBetweenness ℚ)) U_X U_Y U_Z` holds. -/
theorem ex89_canonS_of_mem_Iio_Icc_Ioi {U_X U_Y U_Z : StoneSpectrum (Set ℚ)}
    (hX : Set.Iio (0 : ℚ) ∈ U_X) (hY : Set.Icc (0 : ℚ) 1 ∈ U_Y)
    (hZ : Set.Ioi (1 : ℚ) ∈ U_Z) :
    canonS (fullComplexPS (orderBetweenness ℚ)) U_X U_Y U_Z := by
  rw [canonS_iff]
  refine ⟨Set.Iio 0, hX, Set.Ioi 1, hZ, ?_⟩
  rw [fullComplexPS_suff, ex89_suffBetw_Iio_Ioi]
  exact hY

/-- On `(ℚ, orderBetweenness ℚ)`, `canonS` is nonempty on triples of free ultrafilters, witnessed
by free ultrafilters containing `(-∞, 0)`, `[0, 1]`, and `(1, +∞)`. -/
theorem ex89_exists_free_canonS :
    ∃ U_X U_Y U_Z : StoneSpectrum (Set ℚ),
      IsFreeSetUltrafilter U_X ∧ IsFreeSetUltrafilter U_Y ∧ IsFreeSetUltrafilter U_Z ∧
        Set.Iio (0 : ℚ) ∈ U_X ∧ Set.Icc (0 : ℚ) 1 ∈ U_Y ∧ Set.Ioi (1 : ℚ) ∈ U_Z ∧
        canonS (fullComplexPS (orderBetweenness ℚ)) U_X U_Y U_Z := by
  obtain ⟨hIio, hIcc, hIoi⟩ := ex89_infinite_intervals
  obtain ⟨U_X, hUX, hmX⟩ := exists_isFreeSetUltrafilter_mem_of_infinite hIio
  obtain ⟨U_Y, hUY, hmY⟩ := exists_isFreeSetUltrafilter_mem_of_infinite hIcc
  obtain ⟨U_Z, hUZ, hmZ⟩ := exists_isFreeSetUltrafilter_mem_of_infinite hIoi
  exact ⟨U_X, U_Y, U_Z, hUX, hUY, hUZ, hmX, hmY, hmZ,
    ex89_canonS_of_mem_Iio_Icc_Ioi hmX hmY hmZ⟩

/-- For rationals `r < p`, `p ≤ q`, and `q < s`, `suffBetw (orderBetweenness ℚ)` sends the open
intervals `(r, p)` and `(q, s)` to the closed interval `[p, q]`. -/
theorem ex89_suffBetw_Ioo_Ioo {r p q s : ℚ} (hrp : r < p) (hpq : p ≤ q) (hqs : q < s) :
    suffBetw (orderBetweenness ℚ) (Set.Ioo r p) (Set.Ioo q s) = Set.Icc p q := by
  ext y
  rw [mem_suffBetw_iff, Set.mem_Icc]
  refine ⟨fun hy ↦ ⟨?_, ?_⟩, fun ⟨hpy, hyq⟩ x hx z hz ↦ ?_⟩
  · by_contra hlt
    have hyp : y < p := not_le.mp hlt
    have hmax : max r y < p := max_lt hrp hyp
    have hrx : r ≤ max r y := le_max_left r y
    have hyx : y ≤ max r y := le_max_right r y
    have hxmem : (max r y + p) / 2 ∈ Set.Ioo r p := by
      rw [Set.mem_Ioo]; constructor <;> linarith
    have hzmem : (q + s) / 2 ∈ Set.Ioo q s := by
      rw [Set.mem_Ioo]; constructor <;> linarith
    rcases orderBetweenness_iff.mp (hy _ hxmem _ hzmem) with ⟨hxy, _⟩ | ⟨hzy, _⟩ <;> linarith
  · by_contra hgt
    have hqy : q < y := not_le.mp hgt
    have hmin : q < min y s := lt_min hqy hqs
    have hzy_le : min y s ≤ y := min_le_left y s
    have hzs_le : min y s ≤ s := min_le_right y s
    have hxmem : (r + p) / 2 ∈ Set.Ioo r p := by
      rw [Set.mem_Ioo]; constructor <;> linarith
    have hzmem : (q + min y s) / 2 ∈ Set.Ioo q s := by
      rw [Set.mem_Ioo]; constructor <;> linarith
    rcases orderBetweenness_iff.mp (hy _ hxmem _ hzmem) with ⟨_, hyz⟩ | ⟨_, hyx⟩ <;> linarith
  · rw [Set.mem_Ioo] at hx hz
    exact orderBetweenness_iff.mpr (Or.inl ⟨hx.2.le.trans hpy, hyq.trans hz.1.le⟩)

/-- Repaired middle-slot open-interval criterion on `(ℚ, orderBetweenness ℚ)`: for `r < p < q < s`
and ultrafilters `U₁, U₂` containing `(r, p)` and `(q, s)`, every ultrafilter `U` containing
`(p, q)` satisfies `canonS (fullComplexPS (orderBetweenness ℚ)) U₁ U U₂`, and such a free
ultrafilter `U` exists. -/
theorem ex89_canonS_of_mem_Ioo {r p q s : ℚ} (hrp : r < p) (hpq : p < q) (hqs : q < s)
    {U₁ U₂ : StoneSpectrum (Set ℚ)} (h₁ : Set.Ioo r p ∈ U₁) (h₂ : Set.Ioo q s ∈ U₂) :
    (∀ U : StoneSpectrum (Set ℚ), Set.Ioo p q ∈ U →
      canonS (fullComplexPS (orderBetweenness ℚ)) U₁ U U₂) ∧
    (∃ U : StoneSpectrum (Set ℚ),
      IsFreeSetUltrafilter U ∧ Set.Ioo p q ∈ U ∧
        canonS (fullComplexPS (orderBetweenness ℚ)) U₁ U U₂) := by
  have hall : ∀ U : StoneSpectrum (Set ℚ), Set.Ioo p q ∈ U →
      canonS (fullComplexPS (orderBetweenness ℚ)) U₁ U U₂ := by
    intro U hU
    rw [canonS_iff]
    refine ⟨Set.Ioo r p, h₁, Set.Ioo q s, h₂, ?_⟩
    rw [fullComplexPS_suff, ex89_suffBetw_Ioo_Ioo hrp hpq.le hqs]
    exact U.mem_of_le Set.Ioo_subset_Icc_self hU
  obtain ⟨U, hUfree, hUmem⟩ :=
    exists_isFreeSetUltrafilter_mem_of_infinite (ex89_infinite_Ioo hpq)
  exact ⟨hall, U, hUfree, hUmem, hall U hUmem⟩

/-- On `(ℚ, orderBetweenness ℚ)`, for any `r, p, q : ℚ`, `possBetw` sends `(r, p)` and `(p, q)`
into `(r, q)`. -/
theorem ex89_possBetw_Ioo_subset (r p q : ℚ) :
    possBetw (orderBetweenness ℚ) (Set.Ioo r p) (Set.Ioo p q) ⊆ Set.Ioo r q := by
  intro y hy
  obtain ⟨x, hx, z, hz, hB⟩ := mem_possBetw_iff.mp hy
  rw [Set.mem_Ioo] at hx hz ⊢
  rcases orderBetweenness_iff.mp hB with ⟨hxy, hyz⟩ | ⟨hzy, hyx⟩
  · exact ⟨hx.1.trans_le hxy, hyz.trans_lt hz.2⟩
  · exfalso; linarith

/-- Disproof of the literal transposed argument order `(U₁, U₂, U)` under the middle-slot
definition of `canonQ` and `canonS`: for all `r, p, q, s : ℚ` and all ultrafilters
`U₁, U₂, U : StoneSpectrum (Set ℚ)` with `(r, p) ∈ U₁`, `(q, s) ∈ U₂`, and `(p, q) ∈ U`, both
`canonQ` and `canonS` fail at `(U₁, U₂, U)`. -/
theorem erratum3_ex89_literal_order_false {r p q s : ℚ}
    {U₁ U₂ U : StoneSpectrum (Set ℚ)}
    (h₁ : Set.Ioo r p ∈ U₁) (h₂ : Set.Ioo q s ∈ U₂) (hU : Set.Ioo p q ∈ U) :
    ¬ canonQ (fullComplexPS (orderBetweenness ℚ)) U₁ U₂ U ∧
      ¬ canonS (fullComplexPS (orderBetweenness ℚ)) U₁ U₂ U := by
  have hnotQ : ¬ canonQ (fullComplexPS (orderBetweenness ℚ)) U₁ U₂ U := by
    intro hQ
    have hposs : possBetw (orderBetweenness ℚ) (Set.Ioo r p) (Set.Ioo p q) ∈ U₂ := by
      have hm := canonQ_iff.mp hQ (Set.Ioo r p) h₁ (Set.Ioo p q) hU
      rwa [fullComplexPS_poss] at hm
    have hrq : Set.Ioo r q ∈ U₂ := U₂.mem_of_le (ex89_possBetw_Ioo_subset r p q) hposs
    have hinter : Set.Ioo r q ∩ Set.Ioo q s ∈ U₂ := U₂.inf_mem_iff.mpr ⟨hrq, h₂⟩
    have hempty : Set.Ioo r q ∩ Set.Ioo q s = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨⟨_, htq⟩, ⟨hqt, _⟩⟩ ↦ lt_irrefl q (hqt.trans htq)
    rw [hempty] at hinter
    exact U₂.bot_notMem hinter
  exact ⟨hnotQ, fun hS ↦
    hnotQ (canonS_le_canonQ_fullComplexPS (orderBetweenness ℚ) U₁ U₂ U hS)⟩

/-- Combined comparison for `r < p < q < s` in `ℚ`: whenever `(r, p) ∈ U₁`, `(q, s) ∈ U₂`, and
`(p, q) ∈ U`, the repaired middle-slot relation `canonS _ U₁ U U₂` holds whereas both `canonQ`
and `canonS` fail at the literal transposed triple `(U₁, U₂, U)`. -/
theorem erratum3_ex89_repaired_vs_literal {r p q s : ℚ}
    (hrp : r < p) (hpq : p < q) (hqs : q < s)
    {U₁ U₂ U : StoneSpectrum (Set ℚ)}
    (h₁ : Set.Ioo r p ∈ U₁) (h₂ : Set.Ioo q s ∈ U₂) (hU : Set.Ioo p q ∈ U) :
    canonS (fullComplexPS (orderBetweenness ℚ)) U₁ U U₂ ∧
      ¬ canonQ (fullComplexPS (orderBetweenness ℚ)) U₁ U₂ U ∧
      ¬ canonS (fullComplexPS (orderBetweenness ℚ)) U₁ U₂ U :=
  ⟨(ex89_canonS_of_mem_Ioo hrp hpq hqs h₁ h₂).1 U hU,
    erratum3_ex89_literal_order_false h₁ h₂ hU⟩

/-- Genuine-carrier counterexample witnessing free ultrafilters `U₁, U₂, U` on `Set ℚ` containing
`(0, 1)`, `(2, 3)`, and `(1, 2)` (`0 < 1 < 2 < 3`) for which the repaired middle-slot relation
`canonS _ U₁ U U₂` holds while the literal order `canonS _ U₁ U₂ U` fails. -/
theorem erratum3_ex89_counterexample :
    ∃ (r p q s : ℚ) (U₁ U₂ U : StoneSpectrum (Set ℚ)),
      r < p ∧ p < q ∧ q < s ∧
        IsFreeSetUltrafilter U₁ ∧ IsFreeSetUltrafilter U₂ ∧ IsFreeSetUltrafilter U ∧
        Set.Ioo r p ∈ U₁ ∧ Set.Ioo q s ∈ U₂ ∧ Set.Ioo p q ∈ U ∧
        canonS (fullComplexPS (orderBetweenness ℚ)) U₁ U U₂ ∧
        ¬ canonS (fullComplexPS (orderBetweenness ℚ)) U₁ U₂ U := by
  have hrp : (0 : ℚ) < 1 := by norm_num
  have hpq : (1 : ℚ) < 2 := by norm_num
  have hqs : (2 : ℚ) < 3 := by norm_num
  obtain ⟨U₁, hU₁, hm₁⟩ := exists_isFreeSetUltrafilter_mem_of_infinite (ex89_infinite_Ioo hrp)
  obtain ⟨U₂, hU₂, hm₂⟩ := exists_isFreeSetUltrafilter_mem_of_infinite (ex89_infinite_Ioo hqs)
  obtain ⟨_, U, hU, hmU, hS⟩ := ex89_canonS_of_mem_Ioo hrp hpq hqs hm₁ hm₂
  have hnotS := (erratum3_ex89_literal_order_false hm₁ hm₂ hmU).2
  exact ⟨0, 1, 2, 3, U₁, U₂, U, hrp, hpq, hqs, hU₁, hU₂, hU, hm₁, hm₂, hmU, hS, hnotS⟩

end RationalsExample

end Papers.arxiv_2309_00159
