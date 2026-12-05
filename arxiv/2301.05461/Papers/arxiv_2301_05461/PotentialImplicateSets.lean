module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Endre Boros, Kazuhisa
   Makino, "Hypergraph Horn functions", arXiv:2301.05461, https://arxiv.org/abs/2301.05461.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05461.HornBitvectorOperators

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Hypergraph Horn Functions: Potential Implicate Sets

Characterization, union closure, unique maximal subset existence, fixed-point algorithm
`algPIS`, and polynomial-time computability of potential implicate sets from Section 5.3 of
*Hypergraph Horn Functions* (`hypergraph_horn.tex`), placed
strictly inside `Papers.arxiv_2301_05461`.

## Main declarations

- **Potential implicate set calculus (`l-pimp-iff`, `unique-max-pis`)**:
  `mem_potentialImplicateSets_iff_forall_subset_erase`,
  `empty_mem_potentialImplicateSets`,
  `union_mem_potentialImplicateSets`,
  `existsUnique_max_potentialImplicateSet_subset`.
- **Fixed-point operator and `algPIS` (`alg:pis`, `um-pis-computation`)**:
  `pisStep_subset`, `pisStep_mono`, `pisStep_eq_self_iff`, `algPIS_subset`,
  `algPIS_mem_potentialImplicateSets`, `subset_algPIS_of_mem_potentialImplicateSets`,
  `algPIS_eq_self_iff`, `algPIS_eq_max_potentialImplicateSet_subset`,
  `computableInPolyTime_algPIS`.
- **Non-vacuity witness**:
  `exists_nontrivial_algPIS_fin_three`.

## Source correspondence

- `hypergraph_horn.tex`:
  - Section 5.3, `\label{l-pimp-iff}`, `\label{unique-max-pis}`, `\label{alg:pis}`, and
    `\label{um-pis-computation}` (ll.719–763):
    `mem_potentialImplicateSets_iff_forall_subset_erase`,
    `empty_mem_potentialImplicateSets`,
    `union_mem_potentialImplicateSets`,
    `existsUnique_max_potentialImplicateSet_subset`,
    `pisStep_eq_self_iff`,
    `algPIS_mem_potentialImplicateSets`,
    `subset_algPIS_of_mem_potentialImplicateSets`,
    `algPIS_eq_self_iff`,
    `algPIS_eq_max_potentialImplicateSet_subset`,
    `computableInPolyTime_algPIS`.

## Notes

Notes 2 and 3 in `README.md` affect only the key-realizability statements in
`KeyRealizationTheory.lean` and `KeyRealizationAlgo.lean`; `\label{l-pimp-iff}`,
`\label{unique-max-pis}`, and `\label{um-pis-computation}` hold even without the Sperner
assumption on `K`.
-/

public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Computability Finset

/-! ### 1. Potential Implicate Sets (`l-pimp-iff`, `unique-max-pis`) -/

section PotentialImplicateSets

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Characterization of potential implicate sets (`\label{l-pimp-iff}`): for any hypergraph `K`
(without Sperner or nonemptiness assumptions), `I ∈ potentialImplicateSets K` if and only if for
every `J ∈ K` and `u ∈ J ∩ I`, there exists `J' ∈ K` with `J' ⊆ (J ∪ I).erase u`. -/
theorem mem_potentialImplicateSets_iff_forall_subset_erase
    {K : Finset (Finset V)} {I : Finset V} :
    I ∈ potentialImplicateSets K ↔
      ∀ J ∈ K, ∀ u ∈ J ∩ I, ∃ J' ∈ K, J' ⊆ (J ∪ I).erase u := by
  rw [mem_potentialImplicateSets_iff, isPotentialImplicateSet_iff]
  constructor
  · intro hI J hJ u hu
    obtain ⟨huJ, huI⟩ := Finset.mem_inter.mp hu
    by_contra hno
    push Not at hno
    have hind : K.IsIndepFamily ((J ∪ I).erase u) := Finset.isIndepFamily_iff.mpr hno
    have htr : K.IsTransversal (((J ∪ I).erase u)ᶜ) :=
      Finset.isTransversal_iff_isIndepFamily_compl.mpr (by simpa using hind)
    obtain ⟨T, hTsub, hTmin⟩ := Finset.exists_isMinimalTransversal_subset_of_isTransversal htr
    let S : Finset V := Tᶜ
    have hSc : S ∈ K.transversalDual.complFamily := by
      rw [Finset.mem_complFamily_iff, compl_compl, Finset.mem_transversalDual_iff]; exact hTmin
    have hsubS : (J ∪ I).erase u ⊆ S := fun x hx ↦
      Finset.mem_compl.mpr fun hxT ↦ (Finset.mem_compl.mp (hTsub hxT)) hx
    have hSind : K.IsIndepFamily S :=
      (Finset.mem_maxIndepFamily_iff.mp
        (Finset.transversalDual_complFamily_eq_maxIndepFamily K ▸ hSc)).1
    have huS : u ∉ S := fun huS ↦ Finset.isIndepFamily_iff.mp hSind J hJ fun x hxJ ↦ by
      by_cases hxu : x = u
      · exact hxu ▸ huS
      · exact hsubS (Finset.mem_erase.mpr ⟨hxu, Finset.mem_union_left _ hxJ⟩)
    have hdiff : I \ S = {u} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨fun ⟨hxI, hxS⟩ ↦ ?_, fun hxu ↦ hxu ▸ ⟨huI, huS⟩⟩
      by_contra hxu
      exact hxS (hsubS (Finset.mem_erase.mpr ⟨hxu, Finset.mem_union_right _ hxI⟩))
    have hev := hI S hSc
    rw [evalHornCNF_circularCNF_eq_true_iff] at hev
    exact hev I (Finset.mem_singleton_self I) (by rw [hdiff, Finset.card_singleton])
  · intro hall S hS
    rw [evalHornCNF_circularCNF_eq_true_iff]
    intro E hE
    rw [Finset.mem_singleton] at hE
    rw [hE]
    intro hcard
    obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨huI, huS⟩ := Finset.mem_sdiff.mp (huEq ▸ Finset.mem_singleton_self u)
    have hIsub : I.erase u ⊆ S := fun x hx ↦ by
      obtain ⟨hxne, hxI⟩ := Finset.mem_erase.mp hx
      by_contra hxS
      exact hxne (Finset.mem_singleton.mp (huEq ▸ Finset.mem_sdiff.mpr ⟨hxI, hxS⟩))
    have hmax : K.IsMaxIndepFamily S :=
      Finset.mem_maxIndepFamily_iff.mp
        (Finset.transversalDual_complFamily_eq_maxIndepFamily K ▸ hS)
    have hnot : ¬ K.IsIndepFamily (insert u S) := hmax.2 (insert u S) (Finset.ssubset_insert huS)
    rw [Finset.isIndepFamily_iff] at hnot
    push Not at hnot
    obtain ⟨J, hJK, hJsub⟩ := hnot
    obtain ⟨w, hwJ, hwS⟩ := Finset.not_subset.mp
      (fun hsub ↦ Finset.isIndepFamily_iff.mp hmax.1 J hJK hsub)
    have hwu : w = u := (Finset.mem_insert.mp (hJsub hwJ)).resolve_right hwS
    obtain ⟨J', hJ'K, hJ'sub⟩ := hall J hJK u (Finset.mem_inter.mpr ⟨hwu ▸ hwJ, huI⟩)
    refine Finset.isIndepFamily_iff.mp hmax.1 J' hJ'K fun x hxJ' ↦ ?_
    obtain ⟨hxne, hxJI⟩ := Finset.mem_erase.mp (hJ'sub hxJ')
    rcases Finset.mem_union.mp hxJI with hxJ | hxI
    · exact (Finset.mem_insert.mp (hJsub hxJ)).resolve_left hxne
    · exact hIsub (Finset.mem_erase.mpr ⟨hxne, hxI⟩)

/-- The empty set `∅` belongs to `potentialImplicateSets K` for every hypergraph `K`. -/
theorem empty_mem_potentialImplicateSets (K : Finset (Finset V)) :
    ∅ ∈ potentialImplicateSets K := by
  rw [mem_potentialImplicateSets_iff_forall_subset_erase]
  intro _ _ _ hu; simp at hu

/-- `potentialImplicateSets K` is closed under binary union for every hypergraph `K`. -/
theorem union_mem_potentialImplicateSets {K : Finset (Finset V)} {I₁ I₂ : Finset V}
    (hI₁ : I₁ ∈ potentialImplicateSets K) (hI₂ : I₂ ∈ potentialImplicateSets K) :
    I₁ ∪ I₂ ∈ potentialImplicateSets K := by
  rw [mem_potentialImplicateSets_iff, isPotentialImplicateSet_iff] at hI₁ hI₂ ⊢
  intro S hS
  have hev₁ := hI₁ S hS; have hev₂ := hI₂ S hS
  rw [evalHornCNF_circularCNF_eq_true_iff] at hev₁ hev₂ ⊢
  intro E hE; rcases Finset.mem_singleton.mp hE with rfl; intro hcard
  obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨huU, huS⟩ := Finset.mem_sdiff.mp (huEq ▸ Finset.mem_singleton_self u)
  rcases Finset.mem_union.mp huU with hu₁ | hu₂
  · have hdiff : I₁ \ S = {u} := Finset.Subset.antisymm
      (fun x hx ↦ huEq ▸ Finset.sdiff_subset_sdiff Finset.subset_union_left Subset.rfl hx)
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hu₁, huS⟩))
    exact hev₁ I₁ (Finset.mem_singleton_self I₁) (by rw [hdiff, Finset.card_singleton])
  · have hdiff : I₂ \ S = {u} := Finset.Subset.antisymm
      (fun x hx ↦ huEq ▸ Finset.sdiff_subset_sdiff Finset.subset_union_right Subset.rfl hx)
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hu₂, huS⟩))
    exact hev₂ I₂ (Finset.mem_singleton_self I₂) (by rw [hdiff, Finset.card_singleton])

private lemma sup_mem_potentialImplicateSets {K : Finset (Finset V)} {F : Finset (Finset V)}
    (hF : F ⊆ potentialImplicateSets K) : F.sup id ∈ potentialImplicateSets K := by
  induction F using Finset.induction_on with
  | empty => rw [Finset.sup_empty, bot_eq_empty]; exact empty_mem_potentialImplicateSets K
  | insert I s _ ih =>
    rw [Finset.sup_insert, id_eq]
    exact union_mem_potentialImplicateSets (hF (Finset.mem_insert_self I s))
      (ih fun J hJ ↦ hF (Finset.mem_insert_of_mem hJ))

/-- **Unique maximal potential implicate subset (`\label{unique-max-pis}`)**: for any hypergraph `K`
and any subset `S`, there exists a unique inclusion-maximal potential implicate set for `K`
contained in `S`. -/
theorem existsUnique_max_potentialImplicateSet_subset (K : Finset (Finset V)) (S : Finset V) :
    ∃! I : Finset V,
      I ∈ potentialImplicateSets K ∧ I ⊆ S ∧
        ∀ I' ∈ potentialImplicateSets K, I' ⊆ S → I' ⊆ I := by
  let I₀ : Finset V := ((potentialImplicateSets K).filter (· ⊆ S)).sup id
  refine ⟨I₀, ⟨sup_mem_potentialImplicateSets (Finset.filter_subset _ _),
    Finset.sup_le fun _ hI ↦ (Finset.mem_filter.mp hI).2,
    fun I' hI' hI'S ↦ Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hI', hI'S⟩)⟩, ?_⟩
  rintro I ⟨hI, hIS, hmax⟩
  exact Finset.Subset.antisymm
    (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hI, hIS⟩))
    (Finset.sup_le fun J hJ ↦ hmax J (Finset.mem_filter.mp hJ).1 (Finset.mem_filter.mp hJ).2)

end PotentialImplicateSets

/-! ### 2. Fixed-Point Operator `pisStep` and Algorithm `alg:pis` -/

section AlgPIS

variable {V : Type*} [DecidableEq V]

/-- `pisStep K S` is a subset of `S`. -/
theorem pisStep_subset (K : Finset (Finset V)) (S : Finset V) : pisStep K S ⊆ S :=
  fun _ hu ↦ (mem_pisStep_iff.mp hu).1

/-- `pisStep K` is monotone under inclusion. -/
theorem pisStep_mono (K : Finset (Finset V)) {S T : Finset V} (hST : S ⊆ T) :
    pisStep K S ⊆ pisStep K T := fun u hu ↦ by
  obtain ⟨huS, hfor⟩ := mem_pisStep_iff.mp hu
  refine mem_pisStep_iff.mpr ⟨hST huS, fun J hJ huJ ↦ ?_⟩
  obtain ⟨J', hJ'K, hJ'sub⟩ := hfor J hJ huJ
  exact ⟨J', hJ'K, hJ'sub.trans (Finset.erase_subset_erase u (Finset.union_subset_union_left hST))⟩

/-- `algPIS K S` is a subset of `S`. -/
theorem algPIS_subset (K : Finset (Finset V)) (S : Finset V) : algPIS K S ⊆ S := by
  rw [algPIS_def]
  have hle : ∀ k : ℕ, (pisStep K)^[k] S ⊆ S := fun k ↦ by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (pisStep_subset K _).trans ih
  exact hle S.card

private lemma pisStep_eq_self_of_fixed_iter {K : Finset (Finset V)} {S : Finset V} :
    pisStep K ((pisStep K)^[S.card] S) = (pisStep K)^[S.card] S := by
  let f := pisStep K
  change f (f^[S.card] S) = f^[S.card] S
  have hinter : ∀ {x : Finset V} {i : ℕ}, f (f^[i] x) = f^[i] x → ∀ d : ℕ, f^[i + d] x = f^[i] x :=
    fun hfix d ↦ by
      induction d with
      | zero => rfl
      | succ d ih => rw [Nat.add_succ, Function.iterate_succ_apply', ih, hfix]
  by_cases hex : ∃ i ≤ S.card, f (f^[i] S) = f^[i] S
  · obtain ⟨i, hi, hfix⟩ := hex; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    rw [hd, hinter hfix d, hfix]
  · push Not at hex
    have hcard_le : ∀ k ≤ S.card + 1, (f^[k] S).card + k ≤ S.card := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hlt : (f^[k + 1] S).card < (f^[k] S).card := by
          rw [Function.iterate_succ_apply']
          exact Finset.card_lt_card ((pisStep_subset K _).ssubset_of_ne (hex k (by omega)))
        have hprev := ih (by omega); omega
    have hcontra := hcard_le (S.card + 1) le_rfl; omega

private lemma subset_algPIS_of_pisStep_eq_self {K : Finset (Finset V)} {I S : Finset V}
    (hI : pisStep K I = I) (hIS : I ⊆ S) : I ⊆ algPIS K S := by
  rw [algPIS_def]
  have hiter : ∀ k : ℕ, I ⊆ (pisStep K)^[k] S := fun k ↦ by
    induction k with
    | zero => exact hIS
    | succ k ih => rw [Function.iterate_succ_apply', ← hI]; exact pisStep_mono K ih
  exact hiter S.card

end AlgPIS

section AlgPISFintype

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `pisStep K S = S` if and only if `S ∈ potentialImplicateSets K`. -/
theorem pisStep_eq_self_iff {K : Finset (Finset V)} {S : Finset V} :
    pisStep K S = S ↔ S ∈ potentialImplicateSets K := by
  rw [mem_potentialImplicateSets_iff_forall_subset_erase]
  constructor
  · intro hEq J hJK u hu
    obtain ⟨huJ, huS⟩ := Finset.mem_inter.mp hu
    obtain ⟨J', hJ'K, hJ'sub⟩ := (mem_pisStep_iff.mp (hEq.symm ▸ huS)).2 J hJK huJ
    exact ⟨J', hJ'K, Finset.union_comm S J ▸ hJ'sub⟩
  · intro hall
    refine Finset.Subset.antisymm (pisStep_subset K S) fun u huS ↦
      mem_pisStep_iff.mpr ⟨huS, fun J hJK huJ ↦ ?_⟩
    obtain ⟨J', hJ'K, hJ'sub⟩ := hall J hJK u (Finset.mem_inter.mpr ⟨huJ, huS⟩)
    exact ⟨J', hJ'K, Finset.union_comm J S ▸ hJ'sub⟩

/-- `algPIS K S` is always a potential implicate set for `K`. -/
theorem algPIS_mem_potentialImplicateSets (K : Finset (Finset V)) (S : Finset V) :
    algPIS K S ∈ potentialImplicateSets K := by
  rw [← pisStep_eq_self_iff, algPIS_def]; exact pisStep_eq_self_of_fixed_iter

/-- Every potential implicate set `I ∈ potentialImplicateSets K` with `I ⊆ S` is contained in
`algPIS K S`. -/
theorem subset_algPIS_of_mem_potentialImplicateSets {K : Finset (Finset V)} {I S : Finset V}
    (hI : I ∈ potentialImplicateSets K) (hIS : I ⊆ S) : I ⊆ algPIS K S :=
  subset_algPIS_of_pisStep_eq_self (pisStep_eq_self_iff.mpr hI) hIS

/-- `algPIS K S = S` if and only if `S ∈ potentialImplicateSets K`. -/
theorem algPIS_eq_self_iff {K : Finset (Finset V)} {S : Finset V} :
    algPIS K S = S ↔ S ∈ potentialImplicateSets K :=
  ⟨fun hEq ↦ hEq ▸ algPIS_mem_potentialImplicateSets K S, fun hS ↦
    Finset.Subset.antisymm (algPIS_subset K S)
      (subset_algPIS_of_mem_potentialImplicateSets hS Subset.rfl)⟩

/-- `algPIS K S` is the unique maximal potential implicate set for `K` contained in `S`
(`\label{um-pis-computation}`). -/
theorem algPIS_eq_max_potentialImplicateSet_subset (K : Finset (Finset V)) (S : Finset V) :
    algPIS K S ∈ potentialImplicateSets K ∧
      algPIS K S ⊆ S ∧
      ∀ I ∈ potentialImplicateSets K, I ⊆ S → I ⊆ algPIS K S :=
  ⟨algPIS_mem_potentialImplicateSets K S, algPIS_subset K S,
    fun _ hI hIS ↦ subset_algPIS_of_mem_potentialImplicateSets hI hIS⟩

/-- Concrete non-vacuity witness on `Fin 3`: for `K = {{0, 1}, {2}}` and `S = {0, 1}`,
`algPIS K S` drops down to `∅` (`{0}` is dropped after `{1}` or vice versa), whereas for
`K' = {{0, 1}, {0, 2}, {1, 2}}`, `algPIS K' {0, 1, 2} = {0, 1, 2}` is a nonempty potential
implicate set. -/
theorem exists_nontrivial_algPIS_fin_three :
    ∃ (K₁ K₂ : Finset (Finset (Fin 3))) (S₁ S₂ : Finset (Fin 3)),
      algPIS K₁ S₁ ≠ S₁ ∧ algPIS K₁ S₁ ∈ potentialImplicateSets K₁ ∧
      algPIS K₂ S₂ = S₂ ∧ S₂.Nonempty ∧ algPIS K₂ S₂ ∈ potentialImplicateSets K₂ := by
  let K₁ : Finset (Finset (Fin 3)) := {{0, 1}, {2}}
  let K₂ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
  have h1_not : ({0, 1} : Finset (Fin 3)) ∉ potentialImplicateSets K₁ := by
    rw [mem_potentialImplicateSets_iff_forall_subset_erase]
    intro h
    have h0mem : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := Finset.mem_insert_self 0 {1}
    obtain ⟨J', hJ'K, hJ'sub⟩ := h {0, 1} (Finset.mem_insert_self _ _) 0
      (Finset.mem_inter.mpr ⟨h0mem, h0mem⟩)
    rcases Finset.mem_insert.mp hJ'K with rfl | hJ'K2
    · exact (Finset.mem_erase.mp (hJ'sub h0mem)).1 rfl
    · rw [Finset.mem_singleton] at hJ'K2
      subst hJ'K2
      have h2 := (Finset.mem_erase.mp (hJ'sub (Finset.mem_singleton_self 2))).2
      rw [Finset.union_self] at h2
      rcases Finset.mem_insert.mp h2 with h20 | h21
      · exact absurd (congrArg Fin.val h20) (by omega)
      · rw [Finset.mem_singleton] at h21
        exact absurd (congrArg Fin.val h21) (by omega)
  have h2_mem : ({0, 1, 2} : Finset (Fin 3)) ∈ potentialImplicateSets K₂ := by
    rw [mem_potentialImplicateSets_iff_forall_subset_erase]
    intro J _ u _
    have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro x
      rcases x with ⟨i, hi⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have heq : (J ∪ ({0, 1, 2} : Finset (Fin 3))).erase u = Finset.univ.erase u := by
      rw [huniv, Finset.union_eq_right.mpr (Finset.subset_univ J)]
    have heq_set : ∀ (a b c : Fin 3), a.val ≠ b.val → a.val ≠ c.val → b.val ≠ c.val →
        Finset.univ.erase a = ({b, c} : Finset (Fin 3)) := by
      intro a b c hab hac hbc
      ext x
      rw [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, and_true]
      constructor
      · intro hxa
        have hxa' : x.val ≠ a.val := fun hv ↦ hxa (Fin.ext hv)
        exact (by omega : x.val = b.val ∨ x.val = c.val).imp Fin.ext Fin.ext
      · rintro (rfl | rfl)
        · exact fun h ↦ hab (congrArg Fin.val h.symm)
        · exact fun h ↦ hac (congrArg Fin.val h.symm)
    have hu3 : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by omega
    have hu_mem : Finset.univ.erase u ∈ K₂ := by
      rcases hu3 with h0 | h1 | h2
      · have hu0 : u = 0 := Fin.ext h0
        rw [hu0, heq_set 0 1 2 (by omega) (by omega) (by omega)]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · have hu1 : u = 1 := Fin.ext h1
        rw [hu1, heq_set 1 0 2 (by omega) (by omega) (by omega)]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hu2 : u = 2 := Fin.ext h2
        rw [hu2, heq_set 2 0 1 (by omega) (by omega) (by omega)]
        exact Finset.mem_insert_self _ _
    exact ⟨Finset.univ.erase u, hu_mem, heq.symm.subset⟩
  exact ⟨K₁, K₂, {0, 1}, {0, 1, 2},
    fun hEq ↦ h1_not (algPIS_eq_self_iff.mp hEq), algPIS_mem_potentialImplicateSets K₁ {0, 1},
    algPIS_eq_self_iff.mpr h2_mem, ⟨0, Finset.mem_insert_self 0 {1, 2}⟩,
    algPIS_mem_potentialImplicateSets K₂ {0, 1, 2}⟩

end AlgPISFintype

/-! ### 3. Polynomial-Time Computation of `algPIS` (`um-pis-computation`) -/

/-- Computing `algPIS` on `PISQuery` is in polynomial time (`\label{um-pis-computation}`). -/
theorem computableInPolyTime_algPIS :
    ComputableInPolyTime encodePISQuery (id : List Bool → List Bool)
      (fun q ↦ bitVec q.hg.numVars (algPIS q.hg.toFinset q.subset)) :=
  ((computableInPolyTime_pisQuery_hg.prodMk computableInPolyTime_pisQuery_subsetVec).comp
    computableInPolyTime_algPISVec).of_eq fun q ↦ algPISVec_bitVec q.hg q.subset

end Papers.arxiv_2301_05461
