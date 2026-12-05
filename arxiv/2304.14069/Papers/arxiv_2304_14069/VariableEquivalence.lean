module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Palash Sarkar, "Counting
   unate and balanced monotone Boolean functions", arXiv:2304.14069 (v1),
   https://arxiv.org/abs/2304.14069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14069.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.PiLex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Fin.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Variable-Permutation Equivalence Classes and Equivalence Filtering

Formalizes variable-permutation equivalence results from Subsections 2.1, 4.1, and 4.2 of Biswas
and Sarkar (`arXiv:2304.14069v1`):

1. **Pivotal-coordinate partition**: Quotient bijection
   `equivPropQuotientEquiv` proving $[P]_n = \sum_{i=0}^n \mathsf{nd}\text{-}[P]_i$
   (`equivPropCount_eq_sum`), $\mathsf{nd}\text{-}[P]_{n+1} = [P]_{n+1} - [P]_n$
   (`ndEquivPropCount_succ`), Eq. (11) (`ndEquivCountA_succ`, `ndEquivCountB_succ`), and a
   counterexample showing `IsPermClosed` alone fails
   (`exists_isPermClosed_not_equivPropCount_eq_sum`).
2. **Monotone-to-unate equivalence bounds**: Surjections
   `ndUnateQuotSurj` and `ndBalancedUnateQuotSurj` proving Proposition 10 (`ndEquivCountU_le`,
   `ndEquivCountBU_le`, `equivCountU_le`, `equivCountBU_le`), plus the $n = 2$ AND-function
   strictness witness (`prop_m_u_eq_strict_witness_two`, `ndEquivCountU_two_lt`,
   `equivCountU_two_lt`).
3. **Bit-string reindexing and filtering**: Defines $\pi^\star$
   (`permStar`), proves `bitString_permVars`, and verifies `filterEquivReps` (subset, pairwise
   inequivalence, coverage, strict `bitStringLT` sortedness, and equivalence-class cardinality).

## Main declarations

- `Papers.arxiv_2304_14069.prefixPullback`, `Papers.arxiv_2304_14069.equivPropQuotientEquiv`,
  `Papers.arxiv_2304_14069.equivPropCount_eq_sum`,
  `Papers.arxiv_2304_14069.ndEquivPropCount_succ`,
  `Papers.arxiv_2304_14069.exists_isPermClosed_not_equivPropCount_eq_sum`,
  `Papers.arxiv_2304_14069.ndEquivCountA_succ`, `Papers.arxiv_2304_14069.ndEquivCountB_succ`,
  `Papers.arxiv_2304_14069.ndEquivCountM_succ`,
  `Papers.arxiv_2304_14069.ndEquivCountBM_succ`,
  `Papers.arxiv_2304_14069.ndEquivCountU_succ`, `Papers.arxiv_2304_14069.ndEquivCountBU_succ`,
  `Papers.arxiv_2304_14069.monotone_equiv_small_counts`.
- `Papers.arxiv_2304_14069.ndUnateQuotSurj`,
  `Papers.arxiv_2304_14069.ndBalancedUnateQuotSurj`, `Papers.arxiv_2304_14069.ndEquivCountU_le`,
  `Papers.arxiv_2304_14069.ndEquivCountBU_le`, `Papers.arxiv_2304_14069.equivCountU_le`,
  `Papers.arxiv_2304_14069.equivCountBU_le`,
  `Papers.arxiv_2304_14069.prop_m_u_eq_strict_witness_two`,
  `Papers.arxiv_2304_14069.ndUnateQuotSurj_two_not_injective`,
  `Papers.arxiv_2304_14069.ndEquivCountU_two_lt`,
  `Papers.arxiv_2304_14069.equivCountU_two_lt`.
- `Papers.arxiv_2304_14069.permStar`, `Papers.arxiv_2304_14069.bitString_permVars`,
  `Papers.arxiv_2304_14069.bitStringLT`, `Papers.arxiv_2304_14069.filterEquivRepsAux`,
  `Papers.arxiv_2304_14069.filterEquivReps`,
  `Papers.arxiv_2304_14069.filterEquivReps_length_eq_card_classes`.

## Source correspondence

`main.tex` (`arXiv:2304.14069v1`):

- Section 2 (`main.tex:318-319`): `isUnate_xorShift_iff`, `isUnate_of_monotone_xorShift`.
- Subsection 2.1 (`main.tex:427-446`): `equivPropQuotientEquiv`,
  `equivPropCount_eq_sum`, `ndEquivPropCount_succ`, `ndEquivPropCount_zero`,
  `exists_isPermClosed_not_equivPropCount_eq_sum`, `ndEquivCountA_succ`, `ndEquivCountB_succ`,
  `equivCountM_eq_sum`, `equivCountBM_eq_sum`, `equivCountU_eq_sum`, `equivCountBU_eq_sum`.
- Subsection 2.1 (`main.tex:453-470`): `ndUnateQuotSurj`,
  `ndBalancedUnateQuotSurj`, `ndEquivCountU_le`, `ndEquivCountBU_le`, `equivCountU_le`,
  `equivCountBU_le`, `prop_m_u_eq_strict_witness_two`, `ndUnateQuotSurj_two_not_injective`,
  `ndEquivCountU_two_lt`, `equivCountU_two_lt`.
- Subsection 4.1 (`main.tex:601-627`): `permStar`, `bitString_permVars`,
  `bitStringLT`, `filterEquivRepsAux`, `filterEquivReps`, `filterEquivReps_permStar_iff`,
  `filterEquivReps_subset`, `filterEquivReps_pairwise_not_varsEquiv`, `filterEquivReps_nodup`,
  `filterEquivReps_coverage`, `filterEquivReps_pairwise_bitStringLT`,
  `filterEquivReps_length_eq_card_classes`, `filterEquivReps_length_eq_equivPropCount`,
  `filterEquivReps_length_eq_ndEquivPropCount`.
- Subsections 4.2–4.3 (`main.tex:629-656, 748, 773`): `ndEquivCountM_succ`,
  `ndEquivCountBM_succ`, `ndEquivCountU_succ`, `ndEquivCountBU_succ`,
  `monotone_equiv_small_counts`.

## Formalization Notes

- `main.tex:428-438` assumes only permutation closure, omitting the
  implicit dummy-variable invariance hypothesis (`IsDummyInvariant`);
  `exists_isPermClosed_not_equivPropCount_eq_sum` refutes both Eqs. (9) and (10) without it.
  At $n = 0$, `ndEquivPropCount_zero` states $\mathsf{nd}\text{-}[P]_0 = [P]_0$, while
  `ndEquivPropCount_succ` states the difference formula at positive arity $n + 1$.
-/

public section

namespace Papers.arxiv_2304_14069

open BooleanFunction

private lemma comap_varsSetoid_sound {n : ℕ} {p : ((Fin n → Bool) → Bool) → Prop}
    {a b : {f // p f}} (h : VarsEquiv a.1 b.1) :
    @Quotient.mk _ ((varsSetoid n).comap (Subtype.val : {f // p f} → _)) a =
      @Quotient.mk _ ((varsSetoid n).comap (Subtype.val : {f // p f} → _)) b :=
  Quotient.sound (varsSetoid_r_iff.mpr h)

private lemma comap_varsSetoid_exact {n : ℕ} {p : ((Fin n → Bool) → Bool) → Prop}
    {a b : {f // p f}}
    (h : @Quotient.mk _ ((varsSetoid n).comap (Subtype.val : {f // p f} → _)) a =
      @Quotient.mk _ ((varsSetoid n).comap (Subtype.val : {f // p f} → _)) b) :
    VarsEquiv a.1 b.1 :=
  varsSetoid_r_iff.mp
    (@Quotient.exact _ ((varsSetoid n).comap (Subtype.val : {f // p f} → _)) a b h)

/-! ### Proposition 9: Pivotal-Coordinate Decomposition of Equivalence Classes -/

/-- Pullback of an $i$-variable Boolean function $g$ along `Fin.castLE hi : Fin i → Fin n`,
extending $g$ by $n - i$ trailing dummy variables. -/
def prefixPullback {i n : ℕ} (hi : i ≤ n) (g : (Fin i → Bool) → Bool)
    (x : Fin n → Bool) : Bool :=
  g (x ∘ Fin.castLE hi)

lemma prefixPullback_def {i n : ℕ} (hi : i ≤ n) (g : (Fin i → Bool) → Bool) :
    prefixPullback hi g = fun x ↦ g (x ∘ Fin.castLE hi) := by rfl

@[simp, grind =]
lemma prefixPullback_apply {i n : ℕ} (hi : i ≤ n) (g : (Fin i → Bool) → Bool)
    (x : Fin n → Bool) : prefixPullback hi g x = g (x ∘ Fin.castLE hi) := by rfl

private lemma update_comp_injective {i n : ℕ} {ι : Fin i → Fin n} (hι : Function.Injective ι)
    (x : Fin n → Bool) (k : Fin i) (b : Bool) :
    Function.update x (ι k) b ∘ ι = Function.update (x ∘ ι) k b := by
  ext m; by_cases hm : m = k
  · subst hm; simp
  · simp [Function.update_of_ne (hι.ne hm), hm]

private lemma pivotalCoords_comp_injective {i n : ℕ} {ι : Fin i → Fin n}
    (hι : Function.Injective ι) (g : (Fin i → Bool) → Bool) :
    pivotalCoords (fun x : Fin n → Bool ↦ g (x ∘ ι)) = (pivotalCoords g).map ⟨ι, hι⟩ := by
  classical
  ext j; simp only [mem_pivotalCoords_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨k, ⟨u, hu⟩, hkj⟩ ↦ ?_⟩
  · have hj : ∃ k : Fin i, ι k = j := by
      by_contra hnot
      have heq : ∀ b, Function.update x j b ∘ ι = x ∘ ι := fun b ↦ by
        ext m; exact Function.update_of_ne (fun h ↦ hnot ⟨m, h⟩) _ _
      exact hx (by rw [heq true, heq false])
    rcases hj with ⟨k, rfl⟩
    exact ⟨k, ⟨x ∘ ι, by simpa [update_comp_injective hι] using hx⟩, rfl⟩
  · subst hkj
    let x : Fin n → Bool := fun m ↦ if h : ∃ r : Fin i, ι r = m then u h.choose else false
    have hxu : x ∘ ι = u := by
      ext r; have hex : ∃ r', ι r' = ι r := ⟨r, rfl⟩
      simp only [Function.comp_apply, x, hex, ↓reduceDIte]; rw [hι hex.choose_spec]
    exact ⟨x, by simpa [update_comp_injective hι, hxu] using hu⟩

private lemma pivotalCoords_prefixPullback {i n : ℕ} (hi : i ≤ n)
    (g : (Fin i → Bool) → Bool) :
    pivotalCoords (prefixPullback hi g) = (pivotalCoords g).map (Fin.castLEEmb hi) :=
  pivotalCoords_comp_injective (Fin.castLE_injective hi) g

private lemma card_pivotalCoords_prefixPullback_of_nd {i n : ℕ} (hi : i ≤ n)
    {g : (Fin i → Bool) → Bool} (hg : IsNonDegenerate g) :
    (pivotalCoords (prefixPullback hi g)).card = i := by
  rw [pivotalCoords_prefixPullback, Finset.card_map,
    isNonDegenerate_iff_pivotalCoords_eq_univ.mp hg, Finset.card_univ, Fintype.card_fin]

private lemma exists_perm_on_finset_eq {n : ℕ} {S T : Finset (Fin n)} (hcard : S.card = T.card) :
    ∃ π : Equiv.Perm (Fin n), S.map π.toEmbedding = T := by
  classical
  let e₁ : S ≃ T := Finset.equivOfCardEq hcard
  let e₂ : (Finset.univ \ S : Finset (Fin n)) ≃ (Finset.univ \ T : Finset (Fin n)) :=
    Finset.equivOfCardEq (by simp [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard])
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦ if hj : j ∈ S then (e₁ ⟨j, hj⟩).1
        else (e₂ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1
      invFun := fun k ↦ if hk : k ∈ T then (e₁.symm ⟨k, hk⟩).1
        else (e₂.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).1
      left_inv := fun j ↦ by
        by_cases hj : j ∈ S
        · have hmem : (e₁ ⟨j, hj⟩).1 ∈ T := (e₁ ⟨j, hj⟩).2
          simp [hj, hmem]
        · have hmem : (e₂ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1 ∉ T :=
            (Finset.mem_sdiff.mp (e₂ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).2).2
          simp [hj, hmem]
      right_inv := fun k ↦ by
        by_cases hk : k ∈ T
        · have hmem : (e₁.symm ⟨k, hk⟩).1 ∈ S := (e₁.symm ⟨k, hk⟩).2
          simp [hk, hmem]
        · have hmem : (e₂.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).1 ∉ S :=
            (Finset.mem_sdiff.mp
              (e₂.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).2).2
          simp [hk, hmem] }
  refine ⟨π, Finset.ext fun k ↦ ?_⟩
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  refine ⟨fun ⟨j, hj, hjk⟩ ↦ hjk ▸ (by simp [π, hj] : π j = (e₁ ⟨j, hj⟩).1) ▸ (e₁ ⟨j, hj⟩).2,
    fun hk ↦ ⟨π.symm k, (by simp [π, hk] : π.symm k = (e₁.symm ⟨k, hk⟩).1) ▸
      (e₁.symm ⟨k, hk⟩).2, π.apply_symm_apply k⟩⟩

private def extendPermPrefix {i n : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin i)) :
    Equiv.Perm (Fin n) where
  toFun j := if h : j.val < i then Fin.castLE hi (π ⟨j.val, h⟩) else j
  invFun j := if h : j.val < i then Fin.castLE hi (π.symm ⟨j.val, h⟩) else j
  left_inv j := by by_cases h : j.val < i <;> simp [h, (π ⟨j.val, _⟩).isLt]
  right_inv j := by by_cases h : j.val < i <;> simp [h, (π.symm ⟨j.val, _⟩).isLt]

private lemma varsEquiv_prefixPullback {i n : ℕ} (hi : i ≤ n)
    {g₁ g₂ : (Fin i → Bool) → Bool} (h : VarsEquiv g₁ g₂) :
    VarsEquiv (prefixPullback hi g₁) (prefixPullback hi g₂) := by
  rw [varsEquiv_def] at h ⊢; rcases h with ⟨π, rfl⟩
  refine ⟨extendPermPrefix hi π, funext fun x ↦ ?_⟩
  simp only [permVars_apply, prefixPullback_apply]
  congr 1; ext k; simp [extendPermPrefix, k.isLt]

private lemma varsEquiv_of_varsEquiv_prefixPullback {i n : ℕ} (hi : i ≤ n)
    {g₁ g₂ : (Fin i → Bool) → Bool} (hg₁ : IsNonDegenerate g₁) (hg₂ : IsNonDegenerate g₂)
    (h : VarsEquiv (prefixPullback hi g₁) (prefixPullback hi g₂)) :
    VarsEquiv g₁ g₂ := by
  rw [varsEquiv_def] at h ⊢; rcases h with ⟨π, hπ⟩
  have hpiv : ((Finset.univ : Finset (Fin i)).map (Fin.castLEEmb hi)).map π.toEmbedding =
      (Finset.univ : Finset (Fin i)).map (Fin.castLEEmb hi) := by
    have hmap := pivotalCoords_permVars π (prefixPullback hi g₁)
    rw [hπ, pivotalCoords_prefixPullback, pivotalCoords_prefixPullback,
      isNonDegenerate_iff_pivotalCoords_eq_univ.mp hg₁,
      isNonDegenerate_iff_pivotalCoords_eq_univ.mp hg₂] at hmap
    exact hmap.symm
  have hlt : ∀ k : Fin i, (π (Fin.castLE hi k)).val < i := fun k ↦ by
    have hmem : π (Fin.castLE hi k) ∈
        ((Finset.univ : Finset (Fin i)).map (Fin.castLEEmb hi)).map π.toEmbedding := by simp
    rw [hpiv, Finset.mem_map] at hmem; rcases hmem with ⟨m, _, hm⟩; exact hm ▸ m.isLt
  let σ_to : Fin i → Fin i := fun k ↦ ⟨(π (Fin.castLE hi k)).val, hlt k⟩
  have hσ_inj : Function.Injective σ_to := fun a b hab ↦
    have hval : (σ_to a).val = (σ_to b).val := congrArg Fin.val hab
    Fin.castLE_injective hi (π.injective (Fin.ext hval))
  let σ : Equiv.Perm (Fin i) := Equiv.ofBijective σ_to (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨σ, funext fun u ↦ ?_⟩
  let x : Fin n → Bool := fun j ↦ if h : j.val < i then u ⟨j.val, h⟩ else false
  have hx_cast : x ∘ Fin.castLE hi = u := by ext k; simp [x, k.isLt]
  have hx_perm : (x ∘ π) ∘ Fin.castLE hi = u ∘ σ := by
    ext k; simp only [Function.comp_apply, x, hlt k, ↓reduceDIte]; rfl
  have hfx := congrFun hπ x; simp only [permVars_apply, prefixPullback_apply] at hfx
  rw [hx_perm, hx_cast] at hfx; simpa [permVars_apply] using hfx

/-- Canonical bijection partitioning variable-permutation equivalence classes of $n$-variable
functions in $\mathcal{P}$ by pivotal-coordinate count $i \in \{0, \dots, n\}$ into
equivalence classes of non-degenerate $i$-variable functions in $\mathcal{P}$. -/
noncomputable def equivPropQuotientEquiv {P : BoolProperty}
    (hD : IsDummyInvariant P) (hC : IsPermClosed P) (n : ℕ) :
    ((i : Fin (n + 1)) ×
      Quotient ((varsSetoid i).comap
        (Subtype.val : {g // IsNonDegenerate g ∧ g ∈ P i} → _))) ≃
    Quotient ((varsSetoid n).comap (Subtype.val : {f // f ∈ P n} → _)) :=
  let toFun :
      ((i : Fin (n + 1)) ×
        Quotient ((varsSetoid i).comap
          (Subtype.val : {g // IsNonDegenerate g ∧ g ∈ P i} → _))) →
      Quotient ((varsSetoid n).comap (Subtype.val : {f // f ∈ P n} → _)) :=
    fun ⟨i, q⟩ ↦ Quotient.liftOn q
      (fun g ↦ ⟦⟨prefixPullback (Nat.lt_succ_iff.mp i.isLt) g.1, by
        rw [isDummyInvariant_def] at hD
        exact (hD (Fin.castLEOrderEmb (Nat.lt_succ_iff.mp i.isLt)) g.1).mpr g.2.2⟩⟧)
      (fun _ _ h ↦ comap_varsSetoid_sound
        (varsEquiv_prefixPullback (Nat.lt_succ_iff.mp i.isLt) (varsSetoid_r_iff.mp h)))
  Equiv.ofBijective toFun
    ⟨by
      rintro ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ heq
      induction q₁ using Quotient.inductionOn with
      | _ g₁ => induction q₂ using Quotient.inductionOn with
        | _ g₂ =>
          have hve := comap_varsSetoid_exact heq
          have hi_val : (i₁ : ℕ) = (i₂ : ℕ) := by
            rw [varsEquiv_def] at hve; rcases hve with ⟨π, hπ⟩
            have hpc := congrArg Finset.card (congrArg pivotalCoords hπ)
            rw [pivotalCoords_permVars, Finset.card_map,
              card_pivotalCoords_prefixPullback_of_nd _ g₁.2.1,
              card_pivotalCoords_prefixPullback_of_nd _ g₂.2.1] at hpc
            exact hpc
          obtain rfl : i₁ = i₂ := Fin.ext hi_val
          exact congrArg _ (comap_varsSetoid_sound
            (varsEquiv_of_varsEquiv_prefixPullback (Nat.lt_succ_iff.mp i₁.isLt)
              g₁.2.1 g₂.2.1 hve)),
    by
      intro q; induction q using Quotient.inductionOn with
      | _ f =>
        let S := pivotalCoords f.1; let i := S.card
        have hi : i ≤ n := by simpa [i] using S.card_le_univ
        let T := (Finset.univ : Finset (Fin i)).map (Fin.castLEEmb hi)
        obtain ⟨π, hπ_map⟩ := exists_perm_on_finset_eq (show S.card = T.card by simp [i, T])
        let f' := permVars π f.1
        rw [isPermClosed_def] at hC
        have hf'_P : f' ∈ P n := hC π f.2
        have hf'_piv : pivotalCoords f' = T := by
          dsimp [f']; rw [pivotalCoords_permVars]; exact hπ_map
        let g : (Fin i → Bool) → Bool :=
          fun u ↦ f' (fun j ↦ if h : j.val < i then u ⟨j.val, h⟩ else false)
        have hpull : prefixPullback hi g = f' := by
          ext x; simp only [prefixPullback_apply]; dsimp [g]
          refine eq_of_eqOn_pivotalCoords fun j hj ↦ ?_
          rw [hf'_piv, Finset.mem_map] at hj; rcases hj with ⟨k, _, rfl⟩; simp [k.isLt]
        have hg_P : g ∈ P i := by
          rw [isDummyInvariant_def] at hD; refine (hD (Fin.castLEOrderEmb hi) g).mp ?_
          change prefixPullback hi g ∈ P n; rwa [hpull]
        have hg_nd : IsNonDegenerate g := by
          rw [isNonDegenerate_iff_pivotalCoords_eq_univ]
          exact Finset.map_injective (Fin.castLEEmb hi)
            (by rw [← pivotalCoords_prefixPullback hi g, hpull, hf'_piv])
        have hve : VarsEquiv (prefixPullback hi g) f.1 := by
          rw [hpull]; exact varsEquiv_symm (by rw [varsEquiv_def]; exact ⟨π, rfl⟩)
        exact ⟨⟨⟨i, Nat.lt_succ_of_le hi⟩, ⟦⟨g, hg_nd, hg_P⟩⟧⟩, comap_varsSetoid_sound hve⟩⟩

/-- Equivalence-class sum decomposition for dummy-invariant permutation-closed properties:
$[P]_n = \sum_{i=0}^n \mathsf{nd}\text{-}[P]_i$. -/
theorem equivPropCount_eq_sum {P : BoolProperty}
    (hD : IsDummyInvariant P) (hC : IsPermClosed P) (n : ℕ) :
    equivPropCount P n = ∑ i ∈ Finset.range (n + 1), ndEquivPropCount P i := by
  rw [equivPropCount_def, Nat.card_congr (equivPropQuotientEquiv hD hC n).symm, Nat.card_sigma]
  simp only [← ndEquivPropCount_def]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ ndEquivPropCount P i) (n + 1)

/-- Equivalence-class difference identity at positive arity `n + 1`:
$\mathsf{nd}\text{-}[P]_{n+1} = [P]_{n+1} - [P]_n$. -/
theorem ndEquivPropCount_succ {P : BoolProperty}
    (hD : IsDummyInvariant P) (hC : IsPermClosed P) (n : ℕ) :
    ndEquivPropCount P (n + 1) = equivPropCount P (n + 1) - equivPropCount P n := by
  have h1 := equivPropCount_eq_sum hD hC (n + 1)
  have h0 := equivPropCount_eq_sum hD hC n
  rw [Finset.sum_range_succ, ← h0] at h1; omega

/-- At $n = 0$, $\mathsf{nd}\text{-}[P]_0 = [P]_0$ unconditionally. -/
theorem ndEquivPropCount_zero (P : BoolProperty) :
    ndEquivPropCount P 0 = equivPropCount P 0 := by
  rw [ndEquivPropCount_def, equivPropCount_def]
  exact Nat.card_congr (Quotient.congr
    { toFun := fun f ↦ ⟨f.1, f.2.2⟩, invFun := fun f ↦ ⟨f.1, isNonDegenerate_zero f.1, f.2⟩,
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl } fun _ _ ↦ Iff.rfl)

/-- Counterexample showing `IsPermClosed` alone does not imply the equivalence-class sum or
difference decompositions without `IsDummyInvariant`. -/
theorem exists_isPermClosed_not_equivPropCount_eq_sum :
    ∃ P : BoolProperty,
      IsPermClosed P ∧ ¬ IsDummyInvariant P ∧
      equivPropCount P 1 ≠ ∑ i ∈ Finset.range 2, ndEquivPropCount P i ∧
      ndEquivPropCount P 1 ≠ equivPropCount P 1 - equivPropCount P 0 := by
  let P : BoolProperty := fun n ↦ if n = 1 then Set.univ else ∅
  have hC : IsPermClosed P := by
    rw [isPermClosed_def]; intro n π f hf
    by_cases hn : n = 1
    · subst hn; simp [P]
    · simp [P, hn] at hf
  have hnotD : ¬ IsDummyInvariant P := by
    rw [isDummyInvariant_def]; intro hD
    have hmem := (hD (Fin.castLEOrderEmb (Nat.zero_le 1)) (fun _ ↦ false)).mp
    simp [P] at hmem
  have h0 : equivPropCount P 0 = 0 := by
    rw [equivPropCount_def]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨Quotient.ind fun ⟨_, hf⟩ ↦ by simp [P] at hf⟩)
  have hnd0 : ndEquivPropCount P 0 = 0 := by rw [ndEquivPropCount_zero, h0]
  have heq1 : equivPropCount P 1 = 4 := by
    rw [equivPropCount_def]
    have hquiv :
        Quotient ((varsSetoid 1).comap (Subtype.val : {f // f ∈ P 1} → _)) ≃
          ((Fin 1 → Bool) → Bool) :=
      { toFun := Quotient.lift Subtype.val fun a b h ↦ by
          change (varsSetoid 1).r a.1 b.1 at h
          rw [varsSetoid_r_iff, varsEquiv_def] at h; rcases h with ⟨π, hπ⟩
          have hπ1 : π = Equiv.refl (Fin 1) := Subsingleton.elim _ _
          simpa [hπ1] using hπ
        invFun := fun f ↦ ⟦⟨f, by simp [P]⟩⟧
        left_inv := Quotient.ind fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hquiv, Nat.card_eq_fintype_card]; simp
  have hnd1_le : ndEquivPropCount P 1 ≤ 2 := by
    rw [ndEquivPropCount_def]
    let g : Bool → Quotient ((varsSetoid 1).comap
        (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ P 1} → _)) := fun b ↦
      ⟦⟨fun x ↦ xor (x 0) b, by
        rw [isNonDegenerate_def]; intro i; fin_cases i; rw [isNonDegenerateAt_def]
        exact ⟨fun _ ↦ false, by cases b <;> simp [flipCoord_same]⟩, by simp [P]⟩⟧
    have hg_surj : Function.Surjective g := fun q ↦ by
      induction q using Quotient.inductionOn with
      | _ f =>
        refine ⟨f.1 (fun _ ↦ false), comap_varsSetoid_sound ?_⟩
        rw [varsEquiv_def]; refine ⟨Equiv.refl (Fin 1), funext fun x ↦ ?_⟩
        have hnd := f.2.1; rw [isNonDegenerate_def] at hnd
        have hnd0' := hnd 0
        rw [isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff] at hnd0'
        rcases hnd0' with ⟨α, hα⟩
        have ht : Function.update α 0 true = fun _ ↦ true := by ext j; fin_cases j; simp
        have hf' : Function.update α 0 false = fun _ ↦ false := by ext j; fin_cases j; simp
        rw [ht, hf'] at hα
        rcases (by cases hx : x 0 <;> [exact Or.inl (funext fun j ↦ by fin_cases j; exact hx);
          exact Or.inr (funext fun j ↦ by fin_cases j; exact hx)] :
          x = (fun _ ↦ false) ∨ x = (fun _ ↦ true)) with rfl | rfl
        · simp [permVars_apply]
        · simp only [permVars_apply]
          cases hff : f.1 (fun _ ↦ false) <;> cases hft : f.1 (fun _ ↦ true) <;> simp_all
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective g hg_surj
  refine ⟨P, hC, hnotD, ?_, ?_⟩ <;>
    [rw [Finset.sum_range_succ, Finset.sum_range_one, heq1, hnd0]; rw [heq1, h0]] <;> omega

/-- Equivalence-class difference identity for all Boolean functions:
$\mathsf{nd}\text{-}[A]_{n+1} = [A]_{n+1} - [A]_n$. -/
theorem ndEquivCountA_succ (n : ℕ) :
    ndEquivCountA (n + 1) = equivCountA (n + 1) - equivCountA n := by
  rw [ndEquivCountA_def, equivCountA_def, equivCountA_def]
  exact ndEquivPropCount_succ isDummyInvariant_propAll isPermClosed_propAll n

/-- Equivalence-class difference identity for balanced Boolean functions:
$\mathsf{nd}\text{-}[B]_{n+1} = [B]_{n+1} - [B]_n$. -/
theorem ndEquivCountB_succ (n : ℕ) :
    ndEquivCountB (n + 1) = equivCountB (n + 1) - equivCountB n := by
  rw [ndEquivCountB_def, equivCountB_def, equivCountB_def]
  exact ndEquivPropCount_succ isDummyInvariant_propBalanced isPermClosed_propBalanced n

/-- Equivalence-class sum decomposition for monotone functions:
$[M]_n = \sum_{i=0}^n \mathsf{nd}\text{-}[M]_i$. -/
theorem equivCountM_eq_sum (n : ℕ) :
    equivCountM n = ∑ i ∈ Finset.range (n + 1), ndEquivCountM i := by
  rw [equivCountM_def]; simp only [ndEquivCountM_def]
  exact equivPropCount_eq_sum isDummyInvariant_propMonotone isPermClosed_propMonotone n

/-- Equivalence-class sum decomposition for balanced monotone functions:
$[BM]_n = \sum_{i=0}^n \mathsf{nd}\text{-}[BM]_i$. -/
theorem equivCountBM_eq_sum (n : ℕ) :
    equivCountBM n = ∑ i ∈ Finset.range (n + 1), ndEquivCountBM i := by
  rw [equivCountBM_def]; simp only [ndEquivCountBM_def]
  exact equivPropCount_eq_sum
    isDummyInvariant_propBalancedMonotone isPermClosed_propBalancedMonotone n

/-- Equivalence-class sum decomposition for unate functions:
$[U]_n = \sum_{i=0}^n \mathsf{nd}\text{-}[U]_i$. -/
theorem equivCountU_eq_sum (n : ℕ) :
    equivCountU n = ∑ i ∈ Finset.range (n + 1), ndEquivCountU i := by
  rw [equivCountU_def]; simp only [ndEquivCountU_def]
  exact equivPropCount_eq_sum isDummyInvariant_propUnate isPermClosed_propUnate n

/-- Equivalence-class sum decomposition for balanced unate functions:
$[BU]_n = \sum_{i=0}^n \mathsf{nd}\text{-}[BU]_i$. -/
theorem equivCountBU_eq_sum (n : ℕ) :
    equivCountBU n = ∑ i ∈ Finset.range (n + 1), ndEquivCountBU i := by
  rw [equivCountBU_def]; simp only [ndEquivCountBU_def]
  exact equivPropCount_eq_sum
    isDummyInvariant_propBalancedUnate isPermClosed_propBalancedUnate n

/-- Equivalence-class difference identity for monotone functions:
$\mathsf{nd}\text{-}[M]_{n+1} = [M]_{n+1} - [M]_n$. -/
theorem ndEquivCountM_succ (n : ℕ) :
    ndEquivCountM (n + 1) = equivCountM (n + 1) - equivCountM n := by
  rw [ndEquivCountM_def, equivCountM_def, equivCountM_def]
  exact ndEquivPropCount_succ isDummyInvariant_propMonotone isPermClosed_propMonotone n

/-- Equivalence-class difference identity for balanced monotone functions:
$\mathsf{nd}\text{-}[BM]_{n+1} = [BM]_{n+1} - [BM]_n$. -/
theorem ndEquivCountBM_succ (n : ℕ) :
    ndEquivCountBM (n + 1) = equivCountBM (n + 1) - equivCountBM n := by
  rw [ndEquivCountBM_def, equivCountBM_def, equivCountBM_def]
  exact ndEquivPropCount_succ
    isDummyInvariant_propBalancedMonotone isPermClosed_propBalancedMonotone n

/-- Equivalence-class difference identity for unate functions:
$\mathsf{nd}\text{-}[U]_{n+1} = [U]_{n+1} - [U]_n$. -/
theorem ndEquivCountU_succ (n : ℕ) :
    ndEquivCountU (n + 1) = equivCountU (n + 1) - equivCountU n := by
  rw [ndEquivCountU_def, equivCountU_def, equivCountU_def]
  exact ndEquivPropCount_succ isDummyInvariant_propUnate isPermClosed_propUnate n

/-- Equivalence-class difference identity for balanced unate functions:
$\mathsf{nd}\text{-}[BU]_{n+1} = [BU]_{n+1} - [BU]_n$. -/
theorem ndEquivCountBU_succ (n : ℕ) :
    ndEquivCountBU (n + 1) = equivCountBU (n + 1) - equivCountBU n := by
  rw [ndEquivCountBU_def, equivCountBU_def, equivCountBU_def]
  exact ndEquivPropCount_succ
    isDummyInvariant_propBalancedUnate isPermClosed_propBalancedUnate n

/-! ### Proposition 10: Monotone-to-Unate Equivalence Bounds and Strictness -/

private lemma update_xor_eq {n : ℕ} (α x : Fin n → Bool) (i : Fin n) (b : Bool) :
    (fun j ↦ xor (Function.update x i b j) (α j)) =
      Function.update (fun j ↦ xor (x j) (α j)) i (xor b (α i)) := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma isMonoIncAt_xorShift_iff {n : ℕ} (α : Fin n → Bool)
    (f : (Fin n → Bool) → Bool) (i : Fin n) :
    IsMonoIncAt (xorShift α f) i ↔ if α i then IsMonoDecAt f i else IsMonoIncAt f i := by
  rw [isMonoIncAt_iff, isMonoDecAt_iff, isMonoIncAt_iff]
  have hid : ∀ y : Fin n → Bool, (fun j ↦ xor (xor (y j) (α j)) (α j)) = y := fun y ↦ by
    ext j; cases y j <;> cases α j <;> rfl
  cases hα : α i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · simpa [xorShift_apply, update_xor_eq, hα, hid] using h (fun j ↦ xor (y j) (α j))
    · simpa [xorShift_apply, update_xor_eq, hα] using h (fun j ↦ xor (x j) (α j))
  · simp only [↓reduceIte]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · simpa [xorShift_apply, update_xor_eq, hα, hid] using h (fun j ↦ xor (y j) (α j))
    · simpa [xorShift_apply, update_xor_eq, hα] using h (fun j ↦ xor (x j) (α j))

private lemma isMonoIncAt_negFun_iff {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    IsMonoIncAt (negFun f) i ↔ IsMonoDecAt f i := by
  rw [isMonoIncAt_iff, isMonoDecAt_iff]; refine forall_congr' fun x ↦ ?_
  simp only [negFun_apply]
  cases f (Function.update x i false) <;> cases f (Function.update x i true) <;> decide

private lemma xorShift_negFun {n : ℕ} (α : Fin n → Bool) (f : (Fin n → Bool) → Bool) :
    xorShift α (negFun f) = negFun (xorShift α f) := by
  ext x; simp [xorShift_apply, negFun_apply]

/-- Input XOR translation preserves unateness. -/
lemma isUnate_xorShift_iff {n : ℕ} (α : Fin n → Bool) {f : (Fin n → Bool) → Bool} :
    IsUnate (xorShift α f) ↔ IsUnate f := by
  simp only [isUnate_iff]; refine forall_congr' fun i ↦ ?_
  have hdec : IsMonoDecAt (xorShift α f) i ↔
      if α i then IsMonoIncAt f i else IsMonoDecAt f i := by
    rw [← isMonoIncAt_negFun_iff, ← xorShift_negFun, isMonoIncAt_xorShift_iff]
    cases hα : α i
    · simp only [Bool.false_eq_true, ↓reduceIte, isMonoIncAt_negFun_iff]
    · simp only [↓reduceIte, ← isMonoIncAt_negFun_iff, negFun_negFun]
  rw [isMonoIncAt_xorShift_iff, hdec]; cases α i <;> simp [or_comm]

/-- Any XOR translation of a monotone Boolean function is unate. -/
lemma isUnate_of_monotone_xorShift {n : ℕ} (α : Fin n → Bool)
    {m : (Fin n → Bool) → Bool} (hm : Monotone m) : IsUnate (xorShift α m) :=
  (isUnate_xorShift_iff α).mpr (IsUnate.of_monotone hm)

/-- A Boolean function is unate iff it is an XOR translation of a monotone Boolean function. -/
lemma isUnate_iff_exists_xorShift_monotone {n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsUnate f ↔
      ∃ (α : Fin n → Bool) (m : (Fin n → Bool) → Bool), Monotone m ∧ f = xorShift α m := by
  refine ⟨fun hf ↦ ?_, fun ⟨α, m, hm, h⟩ ↦ h ▸ isUnate_of_monotone_xorShift α hm⟩
  classical
  let α : Fin n → Bool := fun i ↦ !decide (IsMonoIncAt f i)
  have hm : Monotone (xorShift α f) := by
    rw [monotone_iff_forall_isMonoIncAt]; intro i; rw [isMonoIncAt_xorShift_iff]
    by_cases hi : IsMonoIncAt f i
    · have hα : α i = false := by simp only [α, Bool.not_eq_false', decide_eq_true_iff]; exact hi
      simp only [hα, Bool.false_eq_true, ↓reduceIte]; exact hi
    · have hα : α i = true := by
        simp only [α, Bool.not_eq_true', decide_eq_false_iff_not]; exact hi
      simp only [hα, ↓reduceIte]; exact ((isUnate_iff.mp hf) i).resolve_left hi
  exact ⟨α, xorShift α f, hm, (xorShift_xorShift_self α f).symm⟩

/-- Commutation law between input XOR translation and variable permutation:
$(f^\pi)_{\bm{\alpha}} = (f_{\bm{\alpha} \circ \pi})^\pi$. -/
lemma xorShift_permVars {n : ℕ} (α : Fin n → Bool) (π : Equiv.Perm (Fin n))
    (f : (Fin n → Bool) → Bool) :
    xorShift α (permVars π f) = permVars π (xorShift (α ∘ π) f) := by
  ext x; simp only [xorShift_apply, permVars_apply]; rfl

/-- Canonical surjection from $\{0, 1\}^n \times \mathsf{nd}\text{-}[M]_n$ onto
$\mathsf{nd}\text{-}[U]_n$. -/
noncomputable def ndUnateQuotSurj (n : ℕ) :
    (Fin n → Bool) ×
      Quotient ((varsSetoid n).comap
        (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propMonotone n} → _)) →
    Quotient ((varsSetoid n).comap
      (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propUnate n} → _)) :=
  fun ⟨α, q⟩ ↦
    ⟦⟨xorShift α q.out.1, (isNonDegenerate_xorShift_iff α).mpr q.out.2.1,
      mem_propUnate_iff.mpr (isUnate_of_monotone_xorShift α (mem_propMonotone_iff.mp q.out.2.2))⟩⟧

lemma ndUnateQuotSurj_surjective (n : ℕ) : Function.Surjective (ndUnateQuotSurj n) := by
  intro u; induction u using Quotient.inductionOn with
  | _ f =>
    obtain ⟨β, m, hm_mono, hm_eq⟩ :=
      isUnate_iff_exists_xorShift_monotone.mp (mem_propUnate_iff.mp f.2.2)
    let q : Quotient ((varsSetoid n).comap
        (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propMonotone n} → _)) :=
      ⟦⟨m, (isNonDegenerate_xorShift_iff β).mp (hm_eq ▸ f.2.1), mem_propMonotone_iff.mpr hm_mono⟩⟧
    have hve := comap_varsSetoid_exact (Quotient.out_eq q)
    rw [varsEquiv_def] at hve; rcases hve with ⟨π, hπ⟩
    refine ⟨(β ∘ π, q), comap_varsSetoid_sound ?_⟩
    rw [varsEquiv_def]; exact ⟨π, by rw [← xorShift_permVars β π q.out.1, hπ, ← hm_eq]⟩

/-- Canonical surjection from $\{0, 1\}^n \times \mathsf{nd}\text{-}[BM]_n$ onto
$\mathsf{nd}\text{-}[BU]_n$. -/
noncomputable def ndBalancedUnateQuotSurj (n : ℕ) :
    (Fin n → Bool) ×
      Quotient ((varsSetoid n).comap
        (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propBalancedMonotone n} → _)) →
    Quotient ((varsSetoid n).comap
      (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propBalancedUnate n} → _)) :=
  fun ⟨α, q⟩ ↦
    ⟦⟨xorShift α q.out.1, (isNonDegenerate_xorShift_iff α).mpr q.out.2.1,
      mem_propBalancedUnate_iff.mpr
        ⟨(isBalanced_xorShift_iff α).mpr (mem_propBalancedMonotone_iff.mp q.out.2.2).1,
         isUnate_of_monotone_xorShift α (mem_propBalancedMonotone_iff.mp q.out.2.2).2⟩⟩⟧

lemma ndBalancedUnateQuotSurj_surjective (n : ℕ) :
    Function.Surjective (ndBalancedUnateQuotSurj n) := by
  intro u; induction u using Quotient.inductionOn with
  | _ f =>
    obtain ⟨β, m, hm_mono, hm_eq⟩ :=
      isUnate_iff_exists_xorShift_monotone.mp (mem_propBalancedUnate_iff.mp f.2.2).2
    let q : Quotient ((varsSetoid n).comap
        (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propBalancedMonotone n} → _)) :=
      ⟦⟨m, (isNonDegenerate_xorShift_iff β).mp (hm_eq ▸ f.2.1),
        mem_propBalancedMonotone_iff.mpr
          ⟨(isBalanced_xorShift_iff β).mp (hm_eq ▸ (mem_propBalancedUnate_iff.mp f.2.2).1),
            hm_mono⟩⟩⟧
    have hve := comap_varsSetoid_exact (Quotient.out_eq q)
    rw [varsEquiv_def] at hve; rcases hve with ⟨π, hπ⟩
    refine ⟨(β ∘ π, q), comap_varsSetoid_sound ?_⟩
    rw [varsEquiv_def]; exact ⟨π, by rw [← xorShift_permVars β π q.out.1, hπ, ← hm_eq]⟩

/-- Equivalence-class upper bound for non-degenerate unate functions:
$\mathsf{nd}\text{-}[U]_n \le 2^n \cdot \mathsf{nd}\text{-}[M]_n$. -/
theorem ndEquivCountU_le (n : ℕ) : ndEquivCountU n ≤ 2 ^ n * ndEquivCountM n := by
  rw [ndEquivCountU_def, ndEquivPropCount_def, ndEquivCountM_def, ndEquivPropCount_def]
  have hle := Nat.card_le_card_of_surjective (ndUnateQuotSurj n) (ndUnateQuotSurj_surjective n)
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n → Bool), card_boolCube] at hle

/-- Equivalence-class upper bound for non-degenerate balanced unate functions:
$\mathsf{nd}\text{-}[BU]_n \le 2^n \cdot \mathsf{nd}\text{-}[BM]_n$. -/
theorem ndEquivCountBU_le (n : ℕ) : ndEquivCountBU n ≤ 2 ^ n * ndEquivCountBM n := by
  rw [ndEquivCountBU_def, ndEquivPropCount_def, ndEquivCountBM_def, ndEquivPropCount_def]
  have hle := Nat.card_le_card_of_surjective
    (ndBalancedUnateQuotSurj n) (ndBalancedUnateQuotSurj_surjective n)
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n → Bool), card_boolCube] at hle

/-- Equivalence-class upper bound for unate functions: $[U]_n \le 2^n \cdot [M]_n$. -/
theorem equivCountU_le (n : ℕ) : equivCountU n ≤ 2 ^ n * equivCountM n := by
  rw [equivCountU_eq_sum, equivCountM_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact (ndEquivCountU_le i).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))

/-- Equivalence-class upper bound for balanced unate functions: $[BU]_n \le 2^n \cdot [BM]_n$. -/
theorem equivCountBU_le (n : ℕ) : equivCountBU n ≤ 2 ^ n * equivCountBM n := by
  rw [equivCountBU_eq_sum, equivCountBM_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact (ndEquivCountBU_le i).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))

private def and2 (x : Fin 2 → Bool) : Bool := x 0 && x 1

private lemma and2_monotone : Monotone and2 := by
  intro x y hxy; have h0 := hxy 0; have h1 := hxy 1
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    simp_all [and2]

private lemma and2_isNonDegenerate : IsNonDegenerate and2 := by
  rw [isNonDegenerate_def]; intro i
  rw [isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff]
  fin_cases i <;> exact ⟨fun _ ↦ true, by simp [and2]⟩

private lemma and2_permVars (π : Equiv.Perm (Fin 2)) : permVars π and2 = and2 := by
  ext x; simp only [permVars_apply, and2, Function.comp_apply]
  match h0 : π 0, h1 : π 1 with
  | 0, 0 => exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  | 0, 1 => rfl
  | 1, 0 => exact Bool.and_comm _ _
  | 1, 1 => exact absurd (π.injective (h0.trans h1.symm)) (by decide)

/-- Explicit $n = 2$ AND-function witness showing strictness in the monotone-to-unate
equivalence bounds: distinct input translations `![true, false]` and `![false, true]` of
$f(x_0, x_1) = x_0 \land x_1$ yield distinct non-degenerate unate functions $g \ne h$ satisfying
`permVars (Equiv.swap 0 1) g = h`. -/
theorem prop_m_u_eq_strict_witness_two :
    let f : (Fin 2 → Bool) → Bool := fun x ↦ x 0 && x 1
    let g : (Fin 2 → Bool) → Bool := xorShift ![true, false] f
    let h : (Fin 2 → Bool) → Bool := xorShift ![false, true] f
    Monotone f ∧ IsNonDegenerate f ∧
      (![true, false] : Fin 2 → Bool) ≠ ![false, true] ∧
      g ≠ h ∧ IsNonDegenerate g ∧ IsUnate g ∧ IsNonDegenerate h ∧ IsUnate h ∧
      permVars (Equiv.swap 0 1) g = h := by
  dsimp
  refine ⟨and2_monotone, and2_isNonDegenerate,
    fun heq ↦ by have h0 := congrFun heq 0; simp at h0,
    fun heq ↦ by have h0 := congrFun heq ![false, true]; simp [xorShift_apply] at h0,
    (isNonDegenerate_xorShift_iff _).mpr and2_isNonDegenerate,
    isUnate_of_monotone_xorShift _ and2_monotone,
    (isNonDegenerate_xorShift_iff _).mpr and2_isNonDegenerate,
    isUnate_of_monotone_xorShift _ and2_monotone,
    by ext x; simp [permVars_apply, xorShift_apply, Bool.and_comm]⟩

/-- The quotient surjection `ndUnateQuotSurj 2` fails to be injective on the $2$-variable AND
function. -/
theorem ndUnateQuotSurj_two_not_injective : ¬ Function.Injective (ndUnateQuotSurj 2) := by
  intro hinj
  let q₀ : Quotient ((varsSetoid 2).comap
      (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propMonotone 2} → _)) :=
    ⟦⟨and2, and2_isNonDegenerate, mem_propMonotone_iff.mpr and2_monotone⟩⟧
  have hve := comap_varsSetoid_exact (Quotient.out_eq q₀)
  rw [varsEquiv_def] at hve; rcases hve with ⟨π, hπ⟩
  have hqout : q₀.out.1 = and2 := by
    have h1 := congrArg (permVars π.symm) hπ
    rw [permVars_trans, Equiv.self_trans_symm, permVars_refl, and2_permVars] at h1; exact h1
  have hswap : permVars (Equiv.swap 0 1) (xorShift ![true, false] q₀.out.1) =
      xorShift ![false, true] q₀.out.1 :=
    hqout ▸ prop_m_u_eq_strict_witness_two.2.2.2.2.2.2.2.2
  have heq : ndUnateQuotSurj 2 (![true, false], q₀) = ndUnateQuotSurj 2 (![false, true], q₀) :=
    comap_varsSetoid_sound (by rw [varsEquiv_def]; exact ⟨Equiv.swap 0 1, hswap⟩)
  have h0 := congrFun (congrArg Prod.fst (hinj heq)) 0; simp at h0

/-- Strict inequality at $n = 2$ for non-degenerate equivalence classes:
$\mathsf{nd}\text{-}[U]_2 < 2^2 \cdot \mathsf{nd}\text{-}[M]_2$. -/
theorem ndEquivCountU_two_lt : ndEquivCountU 2 < 2 ^ 2 * ndEquivCountM 2 := by
  have hnot := ndUnateQuotSurj_two_not_injective
  rw [Function.Injective] at hnot; push Not at hnot; rcases hnot with ⟨a₁, a₂, heq, hne⟩
  let Φ : {a : (Fin 2 → Bool) × Quotient ((varsSetoid 2).comap
      (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propMonotone 2} → _)) // a ≠ a₁} →
      Quotient ((varsSetoid 2).comap
        (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propUnate 2} → _)) :=
    fun x ↦ ndUnateQuotSurj 2 x.1
  have hsurj : Function.Surjective Φ := fun b ↦ by
    obtain ⟨a, ha⟩ := ndUnateQuotSurj_surjective 2 b
    by_cases ha1 : a = a₁
    · exact ⟨⟨a₂, hne.symm⟩, by simpa [Φ, ← heq, ha1] using ha⟩
    · exact ⟨⟨a, ha1⟩, ha⟩
  have hlt' := lt_of_le_of_lt (Nat.card_le_card_of_surjective Φ hsurj)
    (Finite.card_subtype_lt (p := fun a ↦ a ≠ a₁) (not_not.mpr rfl))
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 2 → Bool), card_boolCube] at hlt'
  simpa [ndEquivCountU_def, ndEquivCountM_def, ndEquivPropCount_def] using hlt'

/-- Strict inequality at $n = 2$ for total equivalence classes: $[U]_2 < 2^2 \cdot [M]_2$. -/
theorem equivCountU_two_lt : equivCountU 2 < 2 ^ 2 * equivCountM 2 := by
  rw [equivCountU_eq_sum, equivCountM_eq_sum, Finset.mul_sum]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : ndEquivCountU 0 ≤ 2 ^ 2 * ndEquivCountM 0 :=
    (ndEquivCountU_le 0).trans (Nat.mul_le_mul_right _ (by decide : 2 ^ 0 ≤ 2 ^ 2))
  have h1 : ndEquivCountU 1 ≤ 2 ^ 2 * ndEquivCountM 1 :=
    (ndEquivCountU_le 1).trans (Nat.mul_le_mul_right _ (by decide : 2 ^ 1 ≤ 2 ^ 2))
  have h2 := ndEquivCountU_two_lt; omega

/-! ### Section 4.1: Bit-String Permutation Reindexing and Filtering Procedure -/

/-- Induced bit-string permutation $\pi^\star \in S_{2^n}$ associated with $\pi \in S_n$. -/
noncomputable def permStar {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 ^ n)) :=
  (boolCubeEquivFin n).symm.trans
    ((Equiv.piCongrLeft' (fun _ ↦ Bool) π.symm).trans (boolCubeEquivFin n))

lemma permStar_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permStar π = (boolCubeEquivFin n).symm.trans
      ((Equiv.piCongrLeft' (fun _ ↦ Bool) π.symm).trans (boolCubeEquivFin n)) := by rfl

@[simp, grind =]
lemma permStar_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin (2 ^ n)) :
    permStar π k = boolCubeEquivFin n ((boolCubeEquivFin n).symm k ∘ π) := by rfl

@[simp]
lemma permStar_refl (n : ℕ) : permStar (Equiv.refl (Fin n)) = Equiv.refl (Fin (2 ^ n)) := by
  ext k; simp

lemma permStar_trans {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    permStar (π₁.trans π₂) = (permStar π₂).trans (permStar π₁) := by
  ext k; simp [Function.comp_assoc]

/-- Bit-string reindexing law: `bitString (permVars π f) k = bitString f (permStar π k)`. -/
theorem bitString_permVars {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : (Fin n → Bool) → Bool) (k : Fin (2 ^ n)) :
    bitString (permVars π f) k = bitString f (permStar π k) := by
  simp [bitString_apply, permVars_apply, permStar_apply]

lemma bitString_permVars_eq_comp {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : (Fin n → Bool) → Bool) :
    bitString (permVars π f) = bitString f ∘ permStar π := by
  ext k; exact bitString_permVars π f k

/-- Strict lexicographic order on $n$-variable Boolean functions via `bitString`. -/
def bitStringLT {n : ℕ} (f g : (Fin n → Bool) → Bool) : Prop :=
  toLex (bitString f) < toLex (bitString g)

lemma bitStringLT_def {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    bitStringLT f g = (toLex (bitString f) < toLex (bitString g)) := by rfl

lemma bitStringLT_iff {n : ℕ} {f g : (Fin n → Bool) → Bool} :
    bitStringLT f g ↔
      ∃ k : Fin (2 ^ n), (∀ j < k, bitString f j = bitString g j) ∧
        bitString f k = false ∧ bitString g k = true := by
  rw [bitStringLT_def]; change Pi.Lex (· < ·) (· < ·) (bitString f) (bitString g) ↔ _
  simp only [Pi.Lex, Bool.lt_iff]

lemma bitStringLT_irrefl {n : ℕ} (f : (Fin n → Bool) → Bool) : ¬ bitStringLT f f := by
  rw [bitStringLT_def]; exact lt_irrefl _

lemma bitStringLT_trans {n : ℕ} {f g h : (Fin n → Bool) → Bool}
    (hfg : bitStringLT f g) (hgh : bitStringLT g h) : bitStringLT f h := by
  rw [bitStringLT_def] at hfg hgh ⊢; exact lt_trans hfg hgh

/-- Incremental equivalence-class filtering loop with accumulator `T`. -/
noncomputable def filterEquivRepsAux {n : ℕ}
    (S T : List ((Fin n → Bool) → Bool)) : List ((Fin n → Bool) → Bool) :=
  match S with
  | [] => T
  | f :: S' =>
    by classical exact
      if ∃ π : Equiv.Perm (Fin n), permVars π f ∈ T then
        filterEquivRepsAux S' T
      else
        filterEquivRepsAux S' (T ++ [f])

/-- Filtering procedure producing a list of pairwise variable-inequivalent representatives for
the `VarsEquiv`-classes intersecting `S`. -/
noncomputable def filterEquivReps {n : ℕ}
    (S : List ((Fin n → Bool) → Bool)) : List ((Fin n → Bool) → Bool) :=
  filterEquivRepsAux S []

lemma filterEquivReps_def {n : ℕ} (S : List ((Fin n → Bool) → Bool)) :
    filterEquivReps S = filterEquivRepsAux S [] := by rfl

@[simp]
lemma filterEquivReps_nil (n : ℕ) :
    filterEquivReps ([] : List ((Fin n → Bool) → Bool)) = [] := by rfl

@[simp]
lemma filterEquivRepsAux_nil {n : ℕ} (T : List ((Fin n → Bool) → Bool)) :
    filterEquivRepsAux [] T = T := by rfl

private lemma filterEquivRepsAux_cons_pos {n : ℕ} (f : (Fin n → Bool) → Bool)
    (S' T : List ((Fin n → Bool) → Bool))
    (h : ∃ π : Equiv.Perm (Fin n), permVars π f ∈ T) :
    filterEquivRepsAux (f :: S') T = filterEquivRepsAux S' T := by
  dsimp [filterEquivRepsAux]; split_ifs; rfl

private lemma filterEquivRepsAux_cons_neg {n : ℕ} (f : (Fin n → Bool) → Bool)
    (S' T : List ((Fin n → Bool) → Bool))
    (h : ¬ ∃ π : Equiv.Perm (Fin n), permVars π f ∈ T) :
    filterEquivRepsAux (f :: S') T = filterEquivRepsAux S' (T ++ [f]) := by
  dsimp [filterEquivRepsAux]; split_ifs; rfl

/-- Array-reindexing equivalence for the filtering membership test. -/
lemma filterEquivReps_permStar_iff {n : ℕ} (f : (Fin n → Bool) → Bool)
    (T : List ((Fin n → Bool) → Bool)) :
    (∃ π : Equiv.Perm (Fin n), permVars π f ∈ T) ↔
      ∃ π : Equiv.Perm (Fin n), bitString f ∘ permStar π ∈ T.map bitString := by
  refine exists_congr fun π ↦ ?_; rw [← bitString_permVars_eq_comp]
  exact ⟨fun h ↦ List.mem_map.mpr ⟨permVars π f, h, rfl⟩, fun h ↦ by
    rcases List.mem_map.mp h with ⟨g, hg, hbg⟩; exact bitString_inj.mp hbg ▸ hg⟩

private lemma mem_filterEquivRepsAux_of_mem_right {n : ℕ}
    (S T : List ((Fin n → Bool) → Bool)) {x : (Fin n → Bool) → Bool} (hx : x ∈ T) :
    x ∈ filterEquivRepsAux S T := by
  induction S generalizing T with
  | nil => simpa using hx
  | cons f S' ih =>
    by_cases h : ∃ π : Equiv.Perm (Fin n), permVars π f ∈ T
    · rw [filterEquivRepsAux_cons_pos f S' T h]; exact ih T hx
    · rw [filterEquivRepsAux_cons_neg f S' T h]
      exact ih (T ++ [f]) (List.mem_append.mpr (Or.inl hx))

private lemma filterEquivRepsAux_subset {n : ℕ}
    (S T : List ((Fin n → Bool) → Bool)) {x : (Fin n → Bool) → Bool}
    (hx : x ∈ filterEquivRepsAux S T) : x ∈ T ∨ x ∈ S := by
  induction S generalizing T with
  | nil => exact Or.inl (by simpa using hx)
  | cons f S' ih =>
    by_cases h : ∃ π : Equiv.Perm (Fin n), permVars π f ∈ T
    · rw [filterEquivRepsAux_cons_pos f S' T h] at hx
      exact (ih T hx).elim Or.inl (fun h' ↦ Or.inr (List.mem_cons_of_mem f h'))
    · rw [filterEquivRepsAux_cons_neg f S' T h] at hx
      rcases ih (T ++ [f]) hx with hTf | hS'
      · rcases List.mem_append.mp hTf with hT | hf
        · exact Or.inl hT
        · rw [List.mem_singleton.mp hf]; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem f hS')

/-- Every element output by `filterEquivReps S` belongs to `S`. -/
theorem filterEquivReps_subset {n : ℕ} {S : List ((Fin n → Bool) → Bool)} :
    filterEquivReps S ⊆ S := fun _ hx ↦
  (filterEquivRepsAux_subset S [] hx).elim (fun h ↦ absurd h List.not_mem_nil) id

private lemma filterEquivRepsAux_pairwise_not_varsEquiv {n : ℕ}
    (S T : List ((Fin n → Bool) → Bool)) (hT : T.Pairwise (fun f g ↦ ¬ VarsEquiv f g)) :
    (filterEquivRepsAux S T).Pairwise (fun f g ↦ ¬ VarsEquiv f g) := by
  induction S generalizing T with
  | nil => simpa using hT
  | cons f S' ih =>
    by_cases h : ∃ π : Equiv.Perm (Fin n), permVars π f ∈ T
    · rw [filterEquivRepsAux_cons_pos f S' T h]; exact ih T hT
    · rw [filterEquivRepsAux_cons_neg f S' T h]
      refine ih (T ++ [f]) (List.pairwise_append.mpr ⟨hT, List.pairwise_singleton _ _, ?_⟩)
      intro t ht y hy; rw [List.mem_singleton.mp hy]; intro hve
      have hve' := varsEquiv_symm hve; rw [varsEquiv_def] at hve'
      rcases hve' with ⟨π, rfl⟩; exact h ⟨π, ht⟩

/-- No two distinct positions in `filterEquivReps S` are variable-permutation equivalent. -/
theorem filterEquivReps_pairwise_not_varsEquiv {n : ℕ} (S : List ((Fin n → Bool) → Bool)) :
    (filterEquivReps S).Pairwise (fun f g ↦ ¬ VarsEquiv f g) :=
  filterEquivRepsAux_pairwise_not_varsEquiv S [] List.Pairwise.nil

/-- The filtered representative list `filterEquivReps S` has no duplicate elements. -/
theorem filterEquivReps_nodup {n : ℕ} (S : List ((Fin n → Bool) → Bool)) :
    (filterEquivReps S).Nodup :=
  (filterEquivReps_pairwise_not_varsEquiv S).imp fun hne h ↦ by
    subst h; exact hne (varsEquiv_refl _)

private lemma filterEquivRepsAux_coverage {n : ℕ}
    (S T : List ((Fin n → Bool) → Bool)) {f : (Fin n → Bool) → Bool} (hf : f ∈ S) :
    ∃ g ∈ filterEquivRepsAux S T, VarsEquiv f g := by
  induction S generalizing T with
  | nil => exact absurd hf List.not_mem_nil
  | cons f₀ S' ih =>
    rcases List.mem_cons.mp hf with rfl | hfS'
    · by_cases h : ∃ π : Equiv.Perm (Fin n), permVars π f ∈ T
      · rcases h with ⟨π, hπ⟩; rw [filterEquivRepsAux_cons_pos f S' T ⟨π, hπ⟩]
        exact ⟨permVars π f, mem_filterEquivRepsAux_of_mem_right S' T hπ,
          by rw [varsEquiv_def]; exact ⟨π, rfl⟩⟩
      · rw [filterEquivRepsAux_cons_neg f S' T h]
        exact ⟨f, mem_filterEquivRepsAux_of_mem_right S' (T ++ [f])
          (List.mem_append.mpr (Or.inr List.mem_cons_self)), varsEquiv_refl f⟩
    · by_cases h : ∃ π : Equiv.Perm (Fin n), permVars π f₀ ∈ T
      · rw [filterEquivRepsAux_cons_pos f₀ S' T h]; exact ih T hfS'
      · rw [filterEquivRepsAux_cons_neg f₀ S' T h]; exact ih (T ++ [f₀]) hfS'

/-- Every Boolean function in `S` is variable-permutation equivalent to some element of
`filterEquivReps S`. -/
theorem filterEquivReps_coverage {n : ℕ} {S : List ((Fin n → Bool) → Bool)}
    {f : (Fin n → Bool) → Bool} (hf : f ∈ S) :
    ∃ g ∈ filterEquivReps S, VarsEquiv f g :=
  filterEquivRepsAux_coverage S [] hf

private lemma filterEquivRepsAux_pairwise_bitStringLT {n : ℕ}
    (S T : List ((Fin n → Bool) → Bool)) (hTS : (T ++ S).Pairwise bitStringLT) :
    (filterEquivRepsAux S T).Pairwise bitStringLT := by
  induction S generalizing T with
  | nil => simpa using hTS
  | cons f S' ih =>
    by_cases h : ∃ π : Equiv.Perm (Fin n), permVars π f ∈ T
    · rw [filterEquivRepsAux_cons_pos f S' T h]
      exact ih T (hTS.sublist (List.Sublist.append_left (List.sublist_cons_self f S') T))
    · rw [filterEquivRepsAux_cons_neg f S' T h]
      exact ih (T ++ [f]) (by simpa [List.append_assoc] using hTS)

/-- If `S` is strictly sorted in lexicographic bit-string order `bitStringLT`, then
`filterEquivReps S` preserves strict sortedness. -/
theorem filterEquivReps_pairwise_bitStringLT {n : ℕ} {S : List ((Fin n → Bool) → Bool)}
    (hS : S.Pairwise bitStringLT) :
    (filterEquivReps S).Pairwise bitStringLT :=
  filterEquivRepsAux_pairwise_bitStringLT S [] hS

private lemma pairwise_rel_of_mem_ne {α : Type*} {r : α → α → Prop} {l : List α}
    (hl : l.Pairwise r) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    r a b ∨ r b a := by
  induction hl with
  | nil => exact absurd ha List.not_mem_nil
  | @cons x xs hxs _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact Or.inl (hxs _ hb')
    · exact Or.inr (hxs _ ha')
    · exact ih ha' hb'

/-- The length of `filterEquivReps S` equals the exact number of `VarsEquiv`-equivalence classes
intersecting `S`. -/
theorem filterEquivReps_length_eq_card_classes {n : ℕ}
    (S : List ((Fin n → Bool) → Bool)) :
    (filterEquivReps S).length =
      Nat.card
        {q : Quotient (varsSetoid n) // ∃ f ∈ S, Quotient.mk (varsSetoid n) f = q} := by
  let R := filterEquivReps S
  have hnodup : R.Nodup := filterEquivReps_nodup S
  have hlen : R.length = Nat.card {g : (Fin n → Bool) → Bool // g ∈ R} := by
    let e : {g : (Fin n → Bool) → Bool // g ∈ R} ≃ Fin R.length :=
      { toFun := fun g ↦ ⟨R.idxOf g.1, List.idxOf_lt_length_iff.mpr g.2⟩
        invFun := fun i ↦ ⟨R[i], List.getElem_mem i.isLt⟩
        left_inv := fun g ↦ Subtype.ext (List.getElem_idxOf _)
        right_inv := fun i ↦ Fin.ext (List.Nodup.idxOf_getElem hnodup i.1 i.isLt) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hlen]
  refine Nat.card_congr (Equiv.ofBijective
    (fun g : {g : (Fin n → Bool) → Bool // g ∈ R} ↦
      ⟨Quotient.mk (varsSetoid n) g.1, ⟨g.1, filterEquivReps_subset g.2, rfl⟩⟩) ⟨?_, ?_⟩)
  · intro g₁ g₂ heq
    have hve := varsSetoid_r_iff.mp (Quotient.exact (congrArg Subtype.val heq))
    by_contra hne
    rcases pairwise_rel_of_mem_ne (filterEquivReps_pairwise_not_varsEquiv S) g₁.2 g₂.2
        (fun h ↦ hne (Subtype.ext h)) with hnot | hnot
    · exact hnot hve
    · exact hnot (varsEquiv_symm hve)
  · rintro ⟨q, f, hfS, rfl⟩
    obtain ⟨g, hgR, hfg⟩ := filterEquivReps_coverage hfS
    exact ⟨⟨g, hgR⟩, Subtype.ext (Quotient.sound (varsSetoid_r_iff.mpr (varsEquiv_symm hfg)))⟩

private lemma card_classes_eq_quotient_pred {n : ℕ} (p : ((Fin n → Bool) → Bool) → Prop)
    {S : List ((Fin n → Bool) → Bool)} (hS : ∀ f, f ∈ S ↔ p f) :
    Nat.card {q : Quotient (varsSetoid n) // ∃ f ∈ S, Quotient.mk (varsSetoid n) f = q} =
      Nat.card (Quotient ((varsSetoid n).comap (Subtype.val : {f // p f} → _))) := by
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift
      (fun f : {f // p f} ↦
        ⟨Quotient.mk (varsSetoid n) f.1, ⟨f.1, (hS f.1).mpr f.2, rfl⟩⟩)
      (fun _ _ h ↦ Subtype.ext (Quotient.sound (show (varsSetoid n).r _ _ from h))))
    ⟨?_, ?_⟩).symm
  · intro q₁ q₂
    induction q₁ using Quotient.inductionOn with
    | _ f₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ f₂ =>
        intro heq
        have hq : Quotient.mk (varsSetoid n) f₁.1 = Quotient.mk (varsSetoid n) f₂.1 :=
          congrArg Subtype.val heq
        exact comap_varsSetoid_sound (varsSetoid_r_iff.mp (Quotient.exact hq))
  · rintro ⟨q, f, hfS, rfl⟩
    exact ⟨⟦⟨f, (hS f).mp hfS⟩⟧, rfl⟩

/-- When `S` enumerates `P n`, `(filterEquivReps S).length` computes `equivPropCount P n`. -/
theorem filterEquivReps_length_eq_equivPropCount {P : BoolProperty} {n : ℕ}
    {S : List ((Fin n → Bool) → Bool)} (hS : ∀ f, f ∈ S ↔ f ∈ P n) :
    (filterEquivReps S).length = equivPropCount P n := by
  rw [filterEquivReps_length_eq_card_classes, equivPropCount_def]
  exact card_classes_eq_quotient_pred (fun f ↦ f ∈ P n) hS

/-- When `S` enumerates non-degenerate functions in `P n`, `(filterEquivReps S).length`
computes `ndEquivPropCount P n`. -/
theorem filterEquivReps_length_eq_ndEquivPropCount {P : BoolProperty} {n : ℕ}
    {S : List ((Fin n → Bool) → Bool)}
    (hS : ∀ f, f ∈ S ↔ IsNonDegenerate f ∧ f ∈ P n) :
    (filterEquivReps S).length = ndEquivPropCount P n := by
  rw [filterEquivReps_length_eq_card_classes, ndEquivPropCount_def]
  exact card_classes_eq_quotient_pred (fun f ↦ IsNonDegenerate f ∧ f ∈ P n) hS

/-! ### Small-$n$ Monotone and Balanced-Monotone Equivalence Counts (Tables 4 and 5) -/

private lemma fin1_nd_mono_eq {f : (Fin 1 → Bool) → Bool} (hnd : IsNonDegenerate f)
    (hm : Monotone f) : f = fun x : Fin 1 → Bool ↦ x 0 := by
  rw [isNonDegenerate_def] at hnd
  obtain ⟨ht, hf⟩ := (Monotone.pivotalCoords_nonempty_iff hm).mp
    ⟨0, isNonDegenerateAt_iff_mem_pivotalCoords.mp (hnd 0)⟩
  ext x; cases hx0 : x 0
  · rw [show x = fun _ : Fin 1 ↦ false from funext fun i ↦ by fin_cases i; exact hx0, hf]
  · rw [show x = fun _ : Fin 1 ↦ true from funext fun i ↦ by fin_cases i; exact hx0, ht]

private lemma ndEquivCountM_one_eq : ndEquivCountM 1 = 1 := by
  have hnd0 : IsNonDegenerate (fun x : Fin 1 → Bool ↦ x 0) := by
    rw [isNonDegenerate_def]; intro i; fin_cases i
    exact isNonDegenerateAt_iff_mem_pivotalCoords.mpr
      (mem_pivotalCoords_iff.mpr ⟨fun _ ↦ false, by decide⟩)
  have huniq : Unique (Quotient ((varsSetoid 1).comap
      (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propMonotone 1} → _))) :=
    ⟨⟨⟦⟨fun x ↦ x 0, hnd0, mem_propMonotone_iff.mpr (monotone_eval_coord 0)⟩⟧⟩,
      Quotient.ind fun ⟨f, hnd, hm⟩ ↦ comap_varsSetoid_sound
        (by
          dsimp only
          rw [fin1_nd_mono_eq hnd (mem_propMonotone_iff.mp hm)]
          exact varsEquiv_refl _)⟩
  rw [ndEquivCountM_def, ndEquivPropCount_def, Nat.card_eq_fintype_card, Fintype.card_unique]

private lemma fin2_nd_mono_eq_and_or {m : (Fin 2 → Bool) → Bool} (hnd : IsNonDegenerate m)
    (hm : Monotone m) : m = (fun x ↦ x 0 && x 1) ∨ m = (fun x ↦ x 0 || x 1) := by
  rw [isNonDegenerate_def] at hnd
  have hx_eq (x : Fin 2 → Bool) : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  obtain ⟨ht, hf⟩ := (Monotone.pivotalCoords_nonempty_iff hm).mp
    ⟨0, isNonDegenerateAt_iff_mem_pivotalCoords.mp (hnd 0)⟩
  have hm00 : m ![false, false] = false := by
    rwa [show (![false, false] : Fin 2 → Bool) = fun _ ↦ false by ext i; fin_cases i <;> rfl]
  have hm11 : m ![true, true] = true := by
    rwa [show (![true, true] : Fin 2 → Bool) = fun _ ↦ true by ext i; fin_cases i <;> rfl]
  have hdep (i c : Fin 2) (hci : c ≠ i) (hc : ∀ x, m x = x c) : False := by
    obtain ⟨_, hα⟩ :=
      mem_pivotalCoords_iff.mp (isNonDegenerateAt_iff_mem_pivotalCoords.mp (hnd i))
    simp [hc, Function.update_of_ne hci] at hα
  have hmid : m ![false, true] = m ![true, false] := by
    by_contra hne; cases h01 : m ![false, true] <;> cases h10 : m ![true, false]
    · exact hne (h01.trans h10.symm)
    · exact hdep 1 0 (by decide) fun x ↦ by
        rw [hx_eq x]; cases x 0 <;> cases x 1 <;> simp [hm00, h01, h10, hm11]
    · exact hdep 0 1 (by decide) fun x ↦ by
        rw [hx_eq x]; cases x 0 <;> cases x 1 <;> simp [hm00, h01, h10, hm11]
    · exact hne (h01.trans h10.symm)
  cases hval : m ![false, true] <;> [left; right] <;>
    (ext x; rw [hx_eq x]; cases x 0 <;> cases x 1 <;> simp [hm00, hm11, hmid.symm, hval])

private lemma ndEquivCountM_two_eq : ndEquivCountM 2 = 2 := by
  let rep : Bool → (Fin 2 → Bool) → Bool
    | false => fun x ↦ x 0 && x 1
    | true => fun x ↦ x 0 || x 1
  have hnd (b : Bool) : IsNonDegenerate (rep b) := by
    rw [isNonDegenerate_def]; intro i
    rw [isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff]
    revert i; cases b <;> decide
  have hm (b : Bool) : Monotone (rep b) := by
    intro x y hxy; revert x y hxy; cases b <;> decide
  let toQ : Bool → Quotient ((varsSetoid 2).comap
      (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propMonotone 2} → _)) := fun b ↦
    ⟦⟨rep b, hnd b, mem_propMonotone_iff.mpr (hm b)⟩⟧
  have hinj : Function.Injective toQ := fun b₁ b₂ heq ↦ by
    have hve := comap_varsSetoid_exact heq
    rw [varsEquiv_def] at hve; rcases hve with ⟨π, hπ⟩
    have hwt := congrArg wt hπ
    rw [wt_permVars] at hwt
    have hw0 : wt (rep false) = 1 := by rw [wt_def, boolSupport_def]; decide
    have hw1 : wt (rep true) = 3 := by rw [wt_def, boolSupport_def]; decide
    cases b₁ <;> cases b₂ <;> simp_all
  have hsurj : Function.Surjective toQ := Quotient.ind fun ⟨f, hndf, hmf⟩ ↦ by
    rcases fin2_nd_mono_eq_and_or hndf (mem_propMonotone_iff.mp hmf) with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  rw [ndEquivCountM_def, ndEquivPropCount_def,
    Nat.card_congr (Equiv.ofBijective toQ ⟨hinj, hsurj⟩).symm,
    Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma ndEquivCountBM_zero_eq : ndEquivCountBM 0 = 0 := by
  rw [ndEquivCountBM_def, ndEquivPropCount_zero, ← equivCountBM_def, equivCountBM_zero]

private lemma ndEquivCountBM_one_eq : ndEquivCountBM 1 = 1 := by
  have hnd0 : IsNonDegenerate (fun x : Fin 1 → Bool ↦ x 0) := by
    rw [isNonDegenerate_def]; intro i; fin_cases i
    exact isNonDegenerateAt_iff_mem_pivotalCoords.mpr
      (mem_pivotalCoords_iff.mpr ⟨fun _ ↦ false, by decide⟩)
  have hbal0 : IsBalanced (fun x : Fin 1 → Bool ↦ x 0) := by
    rw [isBalanced_iff_two_mul_wt, wt_def, boolSupport_def]; decide
  have huniq : Unique (Quotient ((varsSetoid 1).comap
      (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propBalancedMonotone 1} → _))) :=
    ⟨⟨⟦⟨fun x ↦ x 0, hnd0, mem_propBalancedMonotone_iff.mpr ⟨hbal0, monotone_eval_coord 0⟩⟩⟧⟩,
      Quotient.ind fun ⟨f, hnd, hbm⟩ ↦ comap_varsSetoid_sound
        (by
          dsimp only
          rw [fin1_nd_mono_eq hnd (mem_propBalancedMonotone_iff.mp hbm).2]
          exact varsEquiv_refl _)⟩
  rw [ndEquivCountBM_def, ndEquivPropCount_def, Nat.card_eq_fintype_card, Fintype.card_unique]

private lemma ndEquivCountBM_two_eq : ndEquivCountBM 2 = 0 := by
  have hempty : IsEmpty (Quotient ((varsSetoid 2).comap
      (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propBalancedMonotone 2} → _))) :=
    ⟨Quotient.ind fun ⟨f, hnd, hbm⟩ ↦ by
      obtain ⟨hb, hm⟩ := mem_propBalancedMonotone_iff.mp hbm
      have hwt : wt f = 2 := (isBalanced_iff_wt_eq (by omega)).mp hb
      rcases fin2_nd_mono_eq_and_or hnd hm with rfl | rfl
      · have hw : wt (fun x : Fin 2 → Bool ↦ x 0 && x 1) = 1 := by
          rw [wt_def, boolSupport_def]; decide
        omega
      · have hw : wt (fun x : Fin 2 → Bool ↦ x 0 || x 1) = 3 := by
          rw [wt_def, boolSupport_def]; decide
        omega⟩
  rw [ndEquivCountBM_def, ndEquivPropCount_def]; exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- Small-$n$ equivalence-class counts ($n \in \{0, 1, 2\}$) for monotone and balanced-monotone
functions. -/
theorem monotone_equiv_small_counts :
    equivCountM 0 = 2 ∧ ndEquivCountM 0 = 2 ∧
    equivCountM 1 = 3 ∧ ndEquivCountM 1 = 1 ∧
    equivCountM 2 = 5 ∧ ndEquivCountM 2 = 2 ∧
    equivCountBM 0 = 0 ∧ ndEquivCountBM 0 = 0 ∧
    equivCountBM 1 = 1 ∧ ndEquivCountBM 1 = 1 ∧
    equivCountBM 2 = 1 ∧ ndEquivCountBM 2 = 0 := by
  simp only [equivCountM_eq_sum, equivCountBM_eq_sum, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, ndEquivCountM_zero, ndEquivCountM_one_eq,
    ndEquivCountM_two_eq, ndEquivCountBM_zero_eq, ndEquivCountBM_one_eq, ndEquivCountBM_two_eq]
  decide

end Papers.arxiv_2304_14069
