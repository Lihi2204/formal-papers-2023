module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipp D. Denissov, Anton A. Klyachko, "The
   centre of a finitely generated strongly verbally closed group is almost always pure",
   arXiv:2308.06837 (v1), https://arxiv.org/abs/2308.06837v1, DOI:
   https://doi.org/10.1093/qmath/haae038. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Finiteness
public import Papers.arxiv_2308_06837.Basic
public import Papers.arxiv_2308_06837.FunctionLemma
public import Papers.arxiv_2308_06837.SemidirectConstruction

import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Group

/-!
# Main Theorem on Purity of the Centre of Strongly Verbally Closed Groups

Combines the Verbal-closedness lemma, the Algebraic-non-closedness lemma, and the Function lemma
to establish the full Main Theorem (Section 2) and its simplified form (Section 1) from
Denissov–Klyachko (`arXiv:2308.06837v1`), together with a concrete nontrivial family of strongly
verbally closed groups (`Multiplicative (ZMod p)` for prime `p`) witnessing joint non-vacuity.

## Main declarations

* `Papers.arxiv_2308_06837.main_theorem`
* `Papers.arxiv_2308_06837.main_theorem_escapeSet_not_subset_center`
* `Papers.arxiv_2308_06837.fg_quotient_center_of_fg`
* `Papers.arxiv_2308_06837.isPure_center_of_torsion_le_center`
* `Papers.arxiv_2308_06837.isIsolated_center_of_torsion_le_center`
* `Papers.arxiv_2308_06837.isPure_center_of_not_isInfinitelyDecomposable`
* `Papers.arxiv_2308_06837.main_theorem_simplified`
* `Papers.arxiv_2308_06837.isAlgebraicallyClosedIn_of_exists_retraction`
* `Papers.arxiv_2308_06837.isStronglyVerballyClosed_ulift_multiplicative_zmod_prime`
* `Papers.arxiv_2308_06837.isStronglyVerballyClosed_multiplicative_zmod_prime`

## Source correspondence

* `SVC-CE-E.TEX` (`arXiv:2308.06837v1`, Sections 1 and 2):
  - Section 2, Main theorem (lines 414–436, 498–505): `main_theorem` and
    `main_theorem_escapeSet_not_subset_center`.
  - Section 1, Main theorem (a simplified form) (lines 212–220):
    `isPure_center_of_torsion_le_center`, `isIsolated_center_of_torsion_le_center`,
    `isPure_center_of_not_isInfinitelyDecomposable`, and `main_theorem_simplified`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06837

open TauCeti.GroupAlgGeom

universe u

private theorem merge_commuting_product {H : Type*} [Group H] {t n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (hle : n₀ ≤ t) {K : Fin t → Subgroup H}
    (hK : IsCommutingSubgroupProduct t K) {E : Set H}
    (hnc : ∀ i : Fin t, ¬ CentralizesSet (K i) E) :
    ∃ K' : Fin n₀ → Subgroup H,
      IsCommutingSubgroupProduct n₀ K' ∧ ∀ i : Fin n₀, ¬ CentralizesSet (K' i) E := by
  let tail : Subgroup H := ⨆ j : {j : Fin t // n₀ - 1 ≤ j.1}, K j.1
  let K' : Fin n₀ → Subgroup H := fun i ↦
    if h : i.1 < n₀ - 1 then K ⟨i.1, by omega⟩ else tail
  have hcomm_K : ∀ i j : Fin t, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, Commute x y :=
    (isCommutingSubgroupProduct_iff.mp hK).1
  have htop_K : (⨆ i, K i) = ⊤ := (isCommutingSubgroupProduct_iff.mp hK).2
  have hcomm_tail : ∀ a : Fin t, a.1 < n₀ - 1 → ∀ x ∈ K a, ∀ y ∈ tail, Commute x y := by
    intro a ha x hx y hy
    have hy' : y ∈ Subgroup.closure (⋃ j : {j : Fin t // n₀ - 1 ≤ j.1}, (K j.1 : Set H)) := by
      rw [Subgroup.closure_iUnion]
      simpa only [Subgroup.closure_eq] using hy
    clear hy
    induction hy' using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨⟨j, hj⟩, hzj⟩ := Set.mem_iUnion.mp hz
      have hne : a ≠ j := fun h ↦ by subst h; omega
      exact hcomm_K a j hne x hx z hzj
    | one => exact Commute.one_right x
    | mul u v _ _ ihu ihv => exact ihu.mul_right ihv
    | inv u _ ihu => exact ihu.inv_right
  refine ⟨K', isCommutingSubgroupProduct_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i j hij x hx y hy
    by_cases hi : i.1 < n₀ - 1 <;> by_cases hj : j.1 < n₀ - 1
    · simp only [K', hi, hj, ↓reduceDIte] at hx hy
      have hne : (⟨i.1, by omega⟩ : Fin t) ≠ ⟨j.1, by omega⟩ := by
        intro h
        apply hij
        exact Fin.ext (congrArg (Fin.val : Fin t → ℕ) h)
      exact hcomm_K _ _ hne x hx y hy
    · simp only [K', hi, hj, ↓reduceDIte] at hx hy
      exact hcomm_tail ⟨i.1, by omega⟩ hi x hx y hy
    · simp only [K', hi, hj, ↓reduceDIte] at hx hy
      exact (hcomm_tail ⟨j.1, by omega⟩ hj y hy x hx).symm
    · exfalso
      apply hij
      exact Fin.ext (by omega)
  · rw [eq_top_iff, ← htop_K]
    refine iSup_le fun j ↦ ?_
    by_cases hj : j.1 < n₀ - 1
    · have hle' : K j ≤ K' ⟨j.1, by omega⟩ := by
        simp [K', hj]
      exact hle'.trans (le_iSup K' ⟨j.1, by omega⟩)
    · have hge : n₀ - 1 ≤ j.1 := by omega
      have hle1 : K j ≤ tail := le_iSup (fun s : {s : Fin t // n₀ - 1 ≤ s.1} ↦ K s.1) ⟨j, hge⟩
      have hle2 : tail ≤ K' ⟨n₀ - 1, by omega⟩ := by
        simp [K']
      exact (hle1.trans hle2).trans (le_iSup K' ⟨n₀ - 1, by omega⟩)
  · intro i
    by_cases hi : i.1 < n₀ - 1
    · simpa [K', hi] using hnc ⟨i.1, by omega⟩
    · have hsub : K ⟨n₀ - 1, by omega⟩ ≤ K' i := by
        simp only [K', hi, ↓reduceDIte]
        exact le_iSup (fun s : {s : Fin t // n₀ - 1 ≤ s.1} ↦ K s.1)
          ⟨⟨n₀ - 1, by omega⟩, le_rfl⟩
      intro hcent
      apply hnc ⟨n₀ - 1, by omega⟩
      rw [centralizesSet_iff] at hcent ⊢
      intro x hx e he
      exact hcent x (hsub hx) e he

/-- **Main theorem** (Section 2 of `arXiv:2308.06837v1`): if a strongly verbally closed group `H`
is finitely generated modulo its centre and `b ^ (p ^ k)` is a central element that is not the
`p ^ k`-th power of any central element (`p` prime, `k ≥ 1`), then for every `n ≥ 1`, `H`
decomposes into a product of `n` pairwise commuting subgroups none of which centralizes
`{h ∈ H | h ^ (p ^ k) = 1 ∧ Commute h b}`. -/
theorem main_theorem {H : Type u} [Group H]
    (hSVC : IsStronglyVerballyClosed H)
    [Group.FG (H ⧸ Subgroup.center H)]
    {b : H} {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hbZ : b ^ (p ^ k) ∈ Subgroup.center H)
    (hbNotPow : ¬ ∃ z : Subgroup.center H, z ^ (p ^ k) = ⟨b ^ (p ^ k), hbZ⟩) :
    ∀ n : ℕ, 1 ≤ n → ∃ K : Fin n → Subgroup H,
      IsCommutingSubgroupProduct n K ∧
      ∀ i : Fin n, ¬ CentralizesSet (K i) (centralPowEscapeSet H p k b) := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨n₀, hn₀, hno⟩ := hcontra
  have hmax : ∀ (t : ℕ) (K : Fin t → Subgroup H),
      IsCommutingSubgroupProduct t K →
      (∀ i, ¬ CentralizesSet (K i) (centralPowEscapeSet H p k b)) → t ≤ n₀ - 1 := by
    intro t K hK hnc
    by_contra hgt
    have hle : n₀ ≤ t := by omega
    obtain ⟨K', hK', hnc'⟩ := merge_commuting_product hn₀ hle hK hnc
    obtain ⟨i, hi⟩ := hno K' hK'
    exact hnc' i hi
  let m : ℕ := max (n₀ - 1) 1
  have hm : 1 ≤ m := le_max_right _ _
  obtain ⟨S, hFinS, hNeS, F, hvan, hcover⟩ := function_lemma hp hk hm
  have hN : 0 < p ^ k := pow_pos hp.pos k
  have hVC : IsVerballyClosed (diagEmbed b hN hbZ F).range :=
    verbal_closedness_lemma hN hbZ F hvan
  have hinj : Function.Injective (diagEmbed b hN hbZ F) :=
    diagEmbed_injective b hN hbZ F
  have hAC : IsAlgebraicallyClosedIn (diagEmbed b hN hbZ F).range :=
    (isStronglyVerballyClosed_iff.mp hSVC)
      (semidirectPowGroup b hN hbZ F) (diagEmbed b hN hbZ F) hinj hVC
  have hnotAC : ¬ IsAlgebraicallyClosedIn (diagEmbed b hN hbZ F).range :=
    algebraic_non_closedness_lemma hp hk hbZ hbNotPow hmax F hcover
  exact hnotAC hAC

/-- Immediate consequence of the main theorem (parenthetical remark in Section 2 of
`arXiv:2308.06837v1`): under the hypotheses of `main_theorem`, the set
`{h ∈ H | h ^ (p ^ k) = 1 ∧ Commute h b}` is not contained in `Z(H)`. -/
theorem main_theorem_escapeSet_not_subset_center {H : Type u} [Group H]
    (hSVC : IsStronglyVerballyClosed H)
    [Group.FG (H ⧸ Subgroup.center H)]
    {b : H} {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hbZ : b ^ (p ^ k) ∈ Subgroup.center H)
    (hbNotPow : ¬ ∃ z : Subgroup.center H, z ^ (p ^ k) = ⟨b ^ (p ^ k), hbZ⟩) :
    ¬ (centralPowEscapeSet H p k b ⊆ (Subgroup.center H : Set H)) := by
  intro hsub
  obtain ⟨K, _, hnc⟩ := main_theorem hSVC hp hk hbZ hbNotPow 1 le_rfl
  apply hnc 0
  rw [centralizesSet_iff]
  intro x _ e he
  exact Subgroup.mem_center_iff.mp (hsub he) x

/-- Any finitely generated group is finitely generated modulo its centre. -/
theorem fg_quotient_center_of_fg {H : Type*} [Group H] [Group.FG H] :
    Group.FG (H ⧸ Subgroup.center H) :=
  Group.fg_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center H))

/-- If a strongly verbally closed group `H` is finitely generated modulo its centre and every
finite-order element lies in `Z(H)`, then `Z(H)` is pure in `H`. -/
theorem isPure_center_of_torsion_le_center {H : Type u} [Group H]
    (hSVC : IsStronglyVerballyClosed H)
    [Group.FG (H ⧸ Subgroup.center H)]
    (htors : ∀ h : H, IsOfFinOrder h → h ∈ Subgroup.center H) :
    IsPure (Subgroup.center H) := by
  rw [isPure_iff_forall_prime_isPPure]
  intro p hp
  rw [isPPure_iff]
  intro k hk z
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨z', hz'⟩ ↦ ⟨(z' : H), by exact_mod_cast hz'⟩⟩
  by_contra hnot
  have hbZ : b ^ (p ^ k) ∈ Subgroup.center H := hb.symm ▸ z.2
  have hbNotPow : ¬ ∃ z' : Subgroup.center H, z' ^ (p ^ k) = ⟨b ^ (p ^ k), hbZ⟩ := by
    rintro ⟨z', hz'⟩
    apply hnot
    refine ⟨z', Subtype.ext ?_⟩
    have := congrArg Subtype.val hz'
    simpa [hb] using this
  have hnotSub := main_theorem_escapeSet_not_subset_center hSVC hp hk hbZ hbNotPow
  rw [Set.not_subset] at hnotSub
  obtain ⟨h, hhEsc, hhNotZ⟩ := hnotSub
  rw [mem_centralPowEscapeSet] at hhEsc
  have hfin : IsOfFinOrder h :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k, pow_pos hp.pos k, hhEsc.1⟩
  exact hhNotZ (htors h hfin)

/-- Under the hypotheses of `isPure_center_of_torsion_le_center`, the centre `Z(H)` is isolated
in `H` (Section 1 of `arXiv:2308.06837v1`). -/
theorem isIsolated_center_of_torsion_le_center {H : Type u} [Group H]
    (hSVC : IsStronglyVerballyClosed H)
    [Group.FG (H ⧸ Subgroup.center H)]
    (htors : ∀ h : H, IsOfFinOrder h → h ∈ Subgroup.center H) :
    IsIsolated (Subgroup.center H) :=
  (isPure_center_iff_isIsolated htors).mp (isPure_center_of_torsion_le_center hSVC htors)

/-- If a strongly verbally closed group `H` is finitely generated modulo its centre and is not
infinitely decomposable, then `Z(H)` is pure in `H`. -/
theorem isPure_center_of_not_isInfinitelyDecomposable {H : Type u} [Group H]
    (hSVC : IsStronglyVerballyClosed H)
    [Group.FG (H ⧸ Subgroup.center H)]
    (hnotInf : ¬ IsInfinitelyDecomposable H) :
    IsPure (Subgroup.center H) := by
  rw [isPure_iff_forall_prime_isPPure]
  intro p hp
  rw [isPPure_iff]
  intro k hk z
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨z', hz'⟩ ↦ ⟨(z' : H), by exact_mod_cast hz'⟩⟩
  by_contra hnot
  have hbZ : b ^ (p ^ k) ∈ Subgroup.center H := hb.symm ▸ z.2
  have hbNotPow : ¬ ∃ z' : Subgroup.center H, z' ^ (p ^ k) = ⟨b ^ (p ^ k), hbZ⟩ := by
    rintro ⟨z', hz'⟩
    apply hnot
    refine ⟨z', Subtype.ext ?_⟩
    have := congrArg Subtype.val hz'
    simpa [hb] using this
  apply hnotInf
  rw [isInfinitelyDecomposable_iff]
  intro n hn
  obtain ⟨K, hK, hnc⟩ := main_theorem hSVC hp hk hbZ hbNotPow n hn
  refine ⟨K, hK, fun i hle ↦ ?_⟩
  apply hnc i
  rw [centralizesSet_iff]
  intro x hx e _
  exact (Subgroup.mem_center_iff.mp (hle hx) e).symm

/-- **Main theorem (simplified form)** (Section 1 of `arXiv:2308.06837v1`): the centre of a
finitely generated strongly verbally closed group is pure if either all finite-order elements lie
in the centre or the group is not infinitely decomposable. -/
theorem main_theorem_simplified {H : Type u} [Group H] [Group.FG H]
    (hSVC : IsStronglyVerballyClosed H)
    (hcond : (∀ h : H, IsOfFinOrder h → h ∈ Subgroup.center H) ∨
      ¬ IsInfinitelyDecomposable H) :
    IsPure (Subgroup.center H) := by
  have : Group.FG (H ⧸ Subgroup.center H) := fg_quotient_center_of_fg
  rcases hcond with htors | hnotInf
  · exact isPure_center_of_torsion_le_center hSVC htors
  · exact isPure_center_of_not_isInfinitelyDecomposable hSVC hnotInf

/-! ### Retracts and Nontrivial Strongly Verbally Closed Witnesses -/

/-- Any subgroup `H ≤ G` that is a retract of `G` is algebraically closed in `G`. -/
theorem isAlgebraicallyClosedIn_of_exists_retraction {G : Type u} [Group G] {H : Subgroup G}
    (hret : ∃ r : G →* H, ∀ h : H, r (h : G) = h) :
    IsAlgebraicallyClosedIn H := by
  obtain ⟨r, hr⟩ := hret
  rw [isAlgebraicallyClosedIn_iff]
  intro X S _ ⟨v, hv⟩
  refine ⟨r ∘ v, mem_V.mpr fun s hs ↦ ?_⟩
  have hcomp : r.comp H.subtype = MonoidHom.id H := MonoidHom.ext hr
  have hev : r (eval H.subtype v s) = eval (MonoidHom.id H) (r ∘ v) s := by
    rw [← hcomp]
    exact DFunLike.congr_fun r.comp_eval s
  rw [← hev, mem_V.mp hv s hs, map_one]

private theorem exists_commutator_prod_of_mem_commutator {G : Type*} [Group G] {c : G}
    (hc : c ∈ commutator G) :
    ∃ (r : ℕ) (u v : Fin r → G),
      c = ((List.finRange r).map fun i ↦ u i * v i * (u i)⁻¹ * (v i)⁻¹).prod := by
  have hc' : c ∈ Subgroup.closure (commutatorSet G) :=
    commutator_eq_closure G ▸ hc
  clear hc
  induction hc' using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, b, rfl⟩ := hy
    exact ⟨1, fun _ ↦ a, fun _ ↦ b, by simp [commutatorElement_def]⟩
  | one =>
    exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨r₁, u₁, v₁, rfl⟩ := ihx
    obtain ⟨r₂, u₂, v₂, rfl⟩ := ihy
    refine ⟨r₁ + r₂, Fin.append u₁ u₂, Fin.append v₁ v₂, ?_⟩
    rw [← List.prod_append]
    have hfin : List.finRange (r₁ + r₂) =
        (List.finRange r₁).map (Fin.castAdd r₂) ++ (List.finRange r₂).map (Fin.natAdd r₁) := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.getElem_finRange, List.getElem_append, List.length_map,
          List.length_finRange, List.getElem_map]
        split_ifs with h
        · exact Fin.ext rfl
        · exact Fin.ext (by simp; omega)
    rw [hfin, List.map_append, List.map_map, List.map_map]
    congr 2
    · apply List.map_congr_left
      intro i _
      simp [Function.comp]
    · apply List.map_congr_left
      intro i _
      simp [Function.comp]
  | inv x _ ihx =>
    obtain ⟨r, u, v, rfl⟩ := ihx
    refine ⟨r, fun i ↦ v i.rev, fun i ↦ u i.rev, ?_⟩
    have hrev : (List.finRange r).reverse = (List.finRange r).map Fin.rev := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange,
          List.getElem_map]
        exact Fin.ext (by simp [Fin.rev]; omega)
    rw [List.prod_inv_reverse, ← List.map_reverse, ← List.map_reverse, hrev, List.map_map,
      List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    group

private theorem exists_linearFunctional_eq_one {p : ℕ} [Fact p.Prime]
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {v : M} (hv : v ≠ 0) :
    ∃ lam : M →ₗ[ZMod p] ZMod p, lam v = 1 := by
  let spanMap : ZMod p →ₗ[ZMod p] M := LinearMap.toSpanSingleton (ZMod p) M v
  have hspan_inj : Function.Injective spanMap := by
    intro c₁ c₂ h
    have hsub : (c₁ - c₂) • v = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact h
    rcases smul_eq_zero.mp hsub with hc | hv0
    · exact sub_eq_zero.mp hc
    · exact absurd hv0 hv
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range spanMap)
  let coord : LinearMap.range spanMap →ₗ[ZMod p] ZMod p :=
    (LinearEquiv.ofInjective spanMap hspan_inj).symm.toLinearMap
  refine ⟨LinearMap.ofIsCompl hC coord 0, ?_⟩
  have h1 : spanMap 1 = v := one_smul _ _
  have hmem : v ∈ LinearMap.range spanMap := ⟨1, h1⟩
  have hleft : LinearMap.ofIsCompl hC coord 0 v = coord ⟨v, hmem⟩ :=
    LinearMap.ofIsCompl_apply_left hC ⟨v, hmem⟩
  rw [hleft]
  change (LinearEquiv.ofInjective spanMap hspan_inj).symm ⟨v, hmem⟩ = 1
  apply hspan_inj
  have hinv := (LinearEquiv.ofInjective spanMap hspan_inj).apply_symm_apply ⟨v, hmem⟩
  exact (congrArg Subtype.val hinv).trans h1.symm

/-- For every prime `p`, the cyclic group `Multiplicative (ZMod p)` (lifted to any universe `u`)
is strongly verbally closed, providing a concrete nontrivial witness to the hypotheses of the
main theorem and its corollaries. -/
theorem isStronglyVerballyClosed_ulift_multiplicative_zmod_prime {p : ℕ} (hp : p.Prime) :
    IsStronglyVerballyClosed (ULift.{u} (Multiplicative (ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isStronglyVerballyClosed_iff]
  intro G _ ι hinj hVC
  let a : G := ι (ULift.up (Multiplicative.ofAdd (1 : ZMod p)))
  have ha_ne : a ≠ 1 := by
    intro h
    have h1 :
        ULift.up (Multiplicative.ofAdd (1 : ZMod p)) =
          (1 : ULift.{u} (Multiplicative (ZMod p))) :=
      hinj (by simpa [a] using h)
    have h2 : (1 : ZMod p) = 0 := by
      have := congrArg
        (fun x : ULift.{u} (Multiplicative (ZMod p)) ↦ Multiplicative.toAdd x.down) h1
      simp at this
    exact one_ne_zero h2
  let A := Additive (Group.Abelianization G)
  let N : Submodule ℤ A := LinearMap.range ((p : ℤ) • (LinearMap.id : A →ₗ[ℤ] A))
  let M := A ⧸ N
  have hchar : ∀ m : M, p • m = 0 := by
    intro m
    induction m using Submodule.Quotient.induction_on with
    | _ x =>
      change Submodule.Quotient.mk (p • x) = (0 : M)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨x, natCast_zsmul x p⟩
  let toM : G → M := fun g ↦ Submodule.Quotient.mk (Additive.ofMul (Group.Abelianization.of g))
  have htoM_mul : ∀ x y : G, toM (x * y) = toM x + toM y := fun x y ↦ by
    simp [toM]
  have htoM_one : toM 1 = 0 := by
    simp [toM]
  have htoM_a_ne : toM a ≠ 0 := by
    intro hzero
    have hmem : Additive.ofMul (Group.Abelianization.of a) ∈ N :=
      (Submodule.Quotient.mk_eq_zero N).mp hzero
    obtain ⟨y, hy⟩ := hmem
    have hsurj : ∃ x : G, Group.Abelianization.of x = Additive.toMul y :=
      QuotientGroup.mk'_surjective (commutator G) (Additive.toMul y)
    obtain ⟨x, hx⟩ := hsurj
    have hab : Group.Abelianization.of a = Group.Abelianization.of (x ^ p) := by
      have hy' : Group.Abelianization.of a = (Additive.toMul y) ^ p := by
        have h1 : Additive.toMul (p • y) =
            Additive.toMul (Additive.ofMul (Group.Abelianization.of a)) := by
          have := congrArg Additive.toMul hy
          simpa only [LinearMap.smul_apply, LinearMap.id_apply, natCast_zsmul] using this
        rw [toMul_nsmul, toMul_ofMul] at h1
        exact h1.symm
      rw [hy', ← hx, map_pow]
    have hcomm_mem : (x ^ p)⁻¹ * a ∈ commutator G := by
      have hker : Group.Abelianization.of ((x ^ p)⁻¹ * a) = 1 := by
        rw [map_mul, map_inv, hab, inv_mul_cancel]
      exact (Group.Abelianization.ker_of G ▸ hker : (x ^ p)⁻¹ * a ∈ commutator G)
    obtain ⟨r, u, v, hprod⟩ := exists_commutator_prod_of_mem_commutator hcomm_mem
    have ha_eq :
        a = x ^ p * ((List.finRange r).map fun i ↦ u i * v i * (u i)⁻¹ * (v i)⁻¹).prod := by
      rw [← hprod]
      group
    let w : FreeGroup (Fin (1 + (r + r))) :=
      (FreeGroup.of ⟨0, by omega⟩) ^ p *
        ((List.finRange r).map fun i : Fin r ↦
          let fu := FreeGroup.of (⟨1 + i.1, by omega⟩ : Fin (1 + (r + r)))
          let fv := FreeGroup.of (⟨1 + r + i.1, by omega⟩ : Fin (1 + (r + r)))
          fu * fv * fu⁻¹ * fv⁻¹).prod
    let assign : Fin (1 + (r + r)) → G := fun idx ↦
      if h0 : idx.1 = 0 then x
      else if h1 : idx.1 < 1 + r then u ⟨idx.1 - 1, by omega⟩
      else v ⟨idx.1 - (1 + r), by omega⟩
    have hsolG : FreeGroup.lift assign w = a := by
      rw [ha_eq]
      simp only [w, map_mul, map_pow, map_list_prod, List.map_map, FreeGroup.lift_apply_of]
      congr 1
      apply congrArg List.prod
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_def, map_mul, map_inv, FreeGroup.lift_apply_of, assign]
      have h2 : 1 + i.1 < 1 + r := by omega
      have h4 : ¬ (1 + r + i.1 < 1 + r) := by omega
      simp [h2, h4]
    have hVCfin := (isVerballyClosed_iff_fin ι.range).mp hVC
    obtain ⟨φ, hφ⟩ := hVCfin (1 + (r + r)) w ⟨a, ⟨_, rfl⟩⟩ ⟨FreeGroup.lift assign, hsolG⟩
    have hcomm_range : ∀ g₁ g₂ : ι.range, g₁ * g₂ = g₂ * g₁ := by
      rintro ⟨_, ⟨z₁, rfl⟩⟩ ⟨_, ⟨z₂, rfl⟩⟩
      ext
      simp only [Subgroup.coe_mul, ← map_mul]
      exact congrArg ι (mul_comm z₁ z₂)
    have hpow_range : ∀ g : ι.range, g ^ p = 1 := by
      rintro ⟨_, ⟨z, rfl⟩⟩
      ext
      simp only [SubmonoidClass.coe_pow, Subgroup.coe_one, ← map_pow]
      have hz : z ^ p = 1 := by
        cases z with
        | up m =>
          apply ULift.ext
          change Multiplicative.ofAdd (p • Multiplicative.toAdd m) = Multiplicative.ofAdd 0
          simp
      rw [hz, map_one]
    have hφ_one : φ w = 1 := by
      have hcomm1 : ∀ g₁ g₂ : ι.range, g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = 1 := fun g₁ g₂ ↦ by
        rw [hcomm_range g₁ g₂]
        group
      simp only [w, map_mul, map_pow, map_list_prod, List.map_map]
      rw [hpow_range]
      have hlist : ((List.finRange r).map
          (fun i : Fin r ↦
            φ (FreeGroup.of ⟨1 + i.1, by omega⟩) *
              φ (FreeGroup.of ⟨1 + r + i.1, by omega⟩) *
              (φ (FreeGroup.of ⟨1 + i.1, by omega⟩))⁻¹ *
              (φ (FreeGroup.of ⟨1 + r + i.1, by omega⟩))⁻¹)).prod = 1 := by
        have hall : ∀ c ∈ (List.finRange r).map
            (fun i : Fin r ↦
              φ (FreeGroup.of ⟨1 + i.1, by omega⟩) *
                φ (FreeGroup.of ⟨1 + r + i.1, by omega⟩) *
                (φ (FreeGroup.of ⟨1 + i.1, by omega⟩))⁻¹ *
                (φ (FreeGroup.of ⟨1 + r + i.1, by omega⟩))⁻¹), c = 1 := by
          intro c hc
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
          exact hcomm1 _ _
        exact List.prod_eq_one hall
      simpa only [Function.comp_def, map_mul, map_inv, one_mul] using hlist
    rw [hφ_one] at hφ
    exact ha_ne (congrArg Subtype.val hφ.symm)
  obtain ⟨lam, hlam_a⟩ :=
    @exists_linearFunctional_eq_one p _ M _ (AddCommGroup.zmodModule hchar) (toM a) htoM_a_ne
  let r : G →* ι.range :=
    { toFun := fun g ↦ ⟨ι (ULift.up (Multiplicative.ofAdd (lam (toM g)))), ⟨_, rfl⟩⟩
      map_one' := by
        ext
        change ι (ULift.up (Multiplicative.ofAdd (lam (toM 1)))) = 1
        rw [htoM_one, map_zero, ofAdd_zero]
        exact ι.map_one
      map_mul' := fun x y ↦ by
        ext
        change ι (ULift.up (Multiplicative.ofAdd (lam (toM (x * y))))) =
          ι (ULift.up (Multiplicative.ofAdd (lam (toM x)))) *
            ι (ULift.up (Multiplicative.ofAdd (lam (toM y))))
        rw [htoM_mul, map_add, ofAdd_add]
        exact ι.map_mul _ _ }
  apply isAlgebraicallyClosedIn_of_exists_retraction
  refine ⟨r, ?_⟩
  rintro ⟨_, ⟨⟨m⟩, rfl⟩⟩
  ext
  change ι (ULift.up (Multiplicative.ofAdd (lam (toM (ι (ULift.up m)))))) = ι (ULift.up m)
  have hm_pow :
      ULift.up m =
        (ULift.up (Multiplicative.ofAdd (1 : ZMod p))) ^ (Multiplicative.toAdd m).val := by
    apply ULift.ext
    change m = (Multiplicative.ofAdd (1 : ZMod p)) ^ (Multiplicative.toAdd m).val
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have htoM_pow : ∀ (k : ℕ) (g : G), toM (g ^ k) = k • toM g := by
    intro k g
    induction k with
    | zero => simp [htoM_one]
    | succ k ih => rw [pow_succ, htoM_mul, ih, succ_nsmul]
  have hlam_m : lam (toM (ι (ULift.up m))) = Multiplicative.toAdd m := by
    rw [hm_pow, map_pow, htoM_pow, map_nsmul, hlam_a, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hlam_m, ofAdd_toAdd]

/-- Universe-0 specialization of `isStronglyVerballyClosed_ulift_multiplicative_zmod_prime`. -/
theorem isStronglyVerballyClosed_multiplicative_zmod_prime {p : ℕ} (hp : p.Prime) :
    IsStronglyVerballyClosed (Multiplicative (ZMod p)) := by
  have h := isStronglyVerballyClosed_ulift_multiplicative_zmod_prime.{0} hp
  let e : ULift.{0} (Multiplicative (ZMod p)) ≃* Multiplicative (ZMod p) :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact h.of_mulEquiv e

end Papers.arxiv_2308_06837
