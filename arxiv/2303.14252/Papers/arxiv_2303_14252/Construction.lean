module

/- Source paper attribution (adapted work):
Klaas Pieter Hart, "Long chains in the Rudin-Frolík order for uncountable cardinals",
arXiv:2303.14252 (2023-03-24), https://arxiv.org/abs/2303.14252v1.
Original paper copyright (c) 2023 Klaas Pieter Hart.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. -/

public import PaperLib.SetTheory.Cardinal.IndependentMatrix
public import Papers.arxiv_2303_14252.RowGenerator
public import Papers.arxiv_2303_14252.Stratified

/-!
# Triangular Array Construction for Long Rudin--Frolík Chains

This module formalizes Section 1.3 and Section 2 ("The main result"
and "The construction") of Klaas Pieter Hart, *Long chains in the Rudin--Frolík order for
uncountable cardinals* (`arXiv:2303.14252v1`, dated 2023-03-24).

Using an independent matrix of full-cardinality partitions (`Set.IsIndependentMatrix`), the
stage-`α` generating filter matrix `rowFilterGenerator` from
`Papers/arxiv_2303_14252/RowGenerator.lean`, and
the stratified ultrafilter extension theorem
(`Papers.arxiv_2303_14252.exists_stratified_uniform_ultrafilter_matrix`), we construct by
transfinite recursion up to `(Order.succ (2 ^ #K)).ord` a triangular array of $\kappa$-discrete
families of uniform ultrafilters whose rows are stratified and whose columns are linked by iterated
Frolík sums, yielding strictly increasing chains of length $(2^{\#K})^+$ in both the Rudin--Frolík
and Rudin--Keisler orders.

## Main declarations

* `Papers.arxiv_2303_14252.IsIndependentMatrix`,
  `Papers.arxiv_2303_14252.exists_isIndependentMatrix`,
  `Papers.arxiv_2303_14252.cardinal_exists_isIndependentMatrix`: independent matrices of
  full-cardinality partitions and Engelking--Karłowicz's existence theorem (`Section 1.3`).
* `Papers.arxiv_2303_14252.exists_base_row_rudinFrolik`: base-step construction of a
  $\kappa$-discrete family of uniform ultrafilters from the first row of an independent matrix,
  forming a one-element stratified row.
* `Papers.arxiv_2303_14252.nonempty_embedding_toType_lt_set`: embedding of every initial
  segment `{β // β < α}` below `(Order.succ (2 ^ #K)).ord` into `Set K`.
* `Papers.arxiv_2303_14252.exists_triangularArray_rudinFrolik`: existence of the full
  triangular array of $\kappa$-discrete uniform ultrafilter families realizing $(2^{\#K})^+$-long
  chains in `Ultrafilter.RudinFrolikLt` and `Ultrafilter.RudinKeislerLt`.
* `Papers.arxiv_2303_14252.exists_triangularArray_rudinFrolik_nat`,
  `Papers.arxiv_2303_14252.exists_triangularArray_rudinFrolik_aleph1`: concrete non-vacuity
  instantiations on `ℕ` and `(ℵ₁ : Cardinal.{0}).ord.ToType` verifying strict `<_RF` and `<_RK`
  steps on concrete ordinals `0 < 1 < 2`.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2303.14252v1`, dated 2023-03-24):
  * Section 1.3 (`\label{subsec.matrix}`, lines 137--156):
    `Papers.arxiv_2303_14252.IsIndependentMatrix`,
    `Papers.arxiv_2303_14252.exists_isIndependentMatrix`,
    `Papers.arxiv_2303_14252.cardinal_exists_isIndependentMatrix`.
  * Section 2 ("The construction", base step, lines 208--213):
    `Papers.arxiv_2303_14252.exists_base_row_rudinFrolik`.
  * Section 2 ("The construction", lines 232--237):
    `Papers.arxiv_2303_14252.nonempty_embedding_toType_lt_set`.
  * Section 2 ("The main result", lines 159--342): `exists_triangularArray_rudinFrolik`,
    `exists_triangularArray_rudinFrolik_nat`, `exists_triangularArray_rudinFrolik_aleph1`.
-/

public section

namespace Papers.arxiv_2303_14252

open Function Set
open scoped Cardinal

section IndependentMatrixRecall

/-- An `I × K`-indexed matrix `A : I → K → Set α` of subsets of `α` is *independent* if each row
`A ξ` partitions `α` into sets of cardinality `#α` and every finite intersection across distinct
rows has cardinality `#α`. -/
abbrev IsIndependentMatrix {α I K : Type*} (A : I → K → Set α) : Prop :=
  Set.IsIndependentMatrix A

/-- **Engelking--Karłowicz independent matrix theorem**: for every infinite type `α`, there exists
an independent matrix indexed by `Set α × α` of partitions of `α` into `#α`-sized pieces. -/
theorem exists_isIndependentMatrix (α : Type*) [Infinite α] :
    ∃ A : Set α → α → Set α, IsIndependentMatrix A :=
  Set.exists_isIndependentMatrix α

/-- Cardinal form of the Engelking--Karłowicz independent matrix theorem (`2 ^ κ × κ` matrix on
`κ.ord.ToType`). -/
theorem cardinal_exists_isIndependentMatrix {κ : Cardinal} (hκ : ℵ₀ ≤ κ) :
    ∃ A : ((2 : Cardinal) ^ κ).ord.ToType → κ.ord.ToType → Set κ.ord.ToType,
      IsIndependentMatrix A :=
  Cardinal.exists_isIndependentMatrix hκ

end IndependentMatrixRecall

section TriangularConstruction

universe u

/-- For every `α` in `((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType`, the initial segment
`{β // β < α}` embeds into `Set K`. -/
theorem nonempty_embedding_toType_lt_set (K : Type u) :
    ∀ α : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType,
      Nonempty ({β : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType // β < α} ↪ Set K) := by
  intro α
  let Θ : Ordinal.{u} := (Order.succ ((2 : Cardinal.{u}) ^ #K)).ord
  let a := Ordinal.ToType.mk.symm α
  let f : {β : Θ.ToType // β < α} ↪ Set.Iio a.1 :=
    ⟨fun β ↦ ⟨(Ordinal.ToType.mk.symm β.1).1, Ordinal.ToType.mk.symm.lt_iff_lt.mpr β.2⟩,
      fun β₁ β₂ h ↦ Subtype.ext (Ordinal.ToType.mk.symm.injective
        (Subtype.ext (congrArg (fun x : Set.Iio a.1 ↦ x.1) h)))⟩
  have h1 : Cardinal.lift.{u + 1, u} #({β : Θ.ToType // β < α}) ≤
      Cardinal.lift.{u + 1, u} a.1.card := by
    simpa [Ordinal.cardinalMk_Iio] using Cardinal.lift_mk_le'.mpr ⟨f⟩
  have h2 : a.1.card ≤ (2 : Cardinal.{u}) ^ #K :=
    Order.lt_succ_iff.mp (Cardinal.lt_ord.mp a.2)
  have h3 : #({β : Θ.ToType // β < α}) ≤ #(Set K) := by
    rw [Cardinal.mk_set]
    exact Cardinal.lift_le.mp (h1.trans (Cardinal.lift_le.mpr h2))
  exact Cardinal.lift_mk_le'.mp (by simpa using h3)

/-- **Main triangular array construction**: for any infinite type `K`, there exists a triangular
array of partitions `U α β` (`β < α < (Order.succ (2 ^ #K)).ord`) and ultrafilters `u α β η` on
`K` such that every row `u α` is stratified, every `U α β` witnesses `κ`-discreteness of
`u α β`, every `u α β η` is uniform, `u α β η = frolikSum (u α δ) (u δ β η)` for `β < δ < α`, and
`u δ β η <_RF u α β η` as well as `u δ β η <_RK u α β η`. -/
theorem exists_triangularArray_rudinFrolik (K : Type u) [Infinite K] :
    ∃ (U : ∀ α β : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType,
          β < α → K → Set K)
      (u : ∀ α β : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType,
          β < α → K → Ultrafilter K),
      (∀ α, IsStratifiedUltrafilterMatrix
        (fun (β : {β // β < α}) (η : K) ↦ u α β.1 β.2 η)) ∧
      (∀ α β (hβα : β < α),
        Pairwise (Disjoint on U α β hβα) ∧ (⋃ η : K, U α β hβα η) = Set.univ ∧
          (∀ η : K, #(U α β hβα η : Set K) = #K) ∧
          ∀ η : K, U α β hβα η ∈ u α β hβα η) ∧
      (∀ α β (hβα : β < α) (η : K), (u α β hβα η).IsUniform) ∧
      (∀ α β (hβα : β < α), Ultrafilter.IsKappaDiscrete (u α β hβα)) ∧
      (∀ α β δ (hβδ : β < δ) (hδα : δ < α) (η : K),
        u α β (hβδ.trans hδα) η =
          Ultrafilter.frolikSum (u α δ hδα) (u δ β hβδ η)) ∧
      (∀ α β δ (hβδ : β < δ) (hδα : δ < α) (η : K),
        (u δ β hβδ η).RudinFrolikLt (u α β (hβδ.trans hδα) η) ∧
        (u δ β hβδ η).RudinKeislerLt (u α β (hβδ.trans hδα) η)) := by
  classical
  let Θ : Ordinal.{u} := (Order.succ ((2 : Cardinal.{u}) ^ #K)).ord
  let N : Type u := Θ.ToType
  obtain ⟨A, hA⟩ := Set.exists_isIndependentMatrix K
  let idxEmb : ∀ δ : N, {γ : N // γ < δ} ↪ Set K :=
    fun δ ↦ Classical.choice (nonempty_embedding_toType_lt_set K δ)
  let idx : ∀ δ : N, {γ : N // γ < δ} → Set K := fun δ γ ↦ idxEmb δ γ
  have hidx : ∀ δ : N, Function.Injective (idx δ) := fun δ ↦ (idxEmb δ).injective
  let step : ∀ α : N, (∀ δ : N, δ < α → {γ : N // γ < δ} → K → Ultrafilter K) →
      ({β : N // β < α} → K → Ultrafilter K) :=
    fun α uPrev ↦
      if h : IsStratifiedFilterMatrix (rowFilterGenerator A idx α uPrev) ∧
          ∀ β η, rowFilterGenerator A idx α uPrev β η ≤ Filter.uniformFilter K then
        Classical.choose (exists_stratified_uniform_ultrafilter_matrix h.1 h.2)
      else
        fun _ _ ↦ pure (Classical.arbitrary K)
  let uRec : ∀ α : N, {β : N // β < α} → K → Ultrafilter K :=
    WellFounded.fix IsWellOrder.wf step
  have hRec : ∀ α : N,
      IsStratifiedUltrafilterMatrix (uRec α) ∧
        (∀ β η, (uRec α β η : Filter K) ≤
          rowFilterGenerator A idx α (fun δ _ ↦ uRec δ) β η) ∧
        (∀ β η, (uRec α β η).IsUniform) ∧
        (∀ ⦃β δ : N⦄ (hβδ : β < δ) (hδα : δ < α) (η : K),
          uRec α ⟨β, hβδ.trans hδα⟩ η =
            Ultrafilter.frolikSum (uRec α ⟨δ, hδα⟩) (uRec δ ⟨β, hβδ⟩ η)) := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have hPrev_le : ∀ (δ : N) (hδα : δ < α) (γ : {γ : N // γ < δ}) (ζ : K),
          (uRec δ γ ζ : Filter K) ≤
            rowFilterGenerator A idx δ (fun ε _ ↦ uRec ε) γ ζ :=
        fun δ hδα ↦ (ih δ hδα).2.1
      have hPrev_unif : ∀ (δ : N) (hδα : δ < α) (γ : {γ : N // γ < δ}) (ζ : K),
          (uRec δ γ ζ).IsUniform :=
        fun δ hδα ↦ (ih δ hδα).2.2.1
      have hPrev_sum : ∀ ⦃γ δ ε : N⦄ (hγδ : γ < δ) (hδε : δ < ε) (hεα : ε < α) (ζ : K),
          uRec ε ⟨γ, hγδ.trans hδε⟩ ζ =
            Ultrafilter.frolikSum (uRec ε ⟨δ, hδε⟩) (uRec δ ⟨γ, hγδ⟩ ζ) :=
        fun γ δ ε hγδ hδε hεα ζ ↦ (ih ε hεα).2.2.2 hγδ hδε ζ
      have hStratF : IsStratifiedFilterMatrix
          (rowFilterGenerator A idx α (fun δ _ ↦ uRec δ)) :=
        isStratifiedFilterMatrix_rowFilterGenerator hA idx α (hidx α) (fun δ _ ↦ uRec δ)
          hPrev_le hPrev_unif hPrev_sum
      have hUnifF : ∀ β η,
          rowFilterGenerator A idx α (fun δ _ ↦ uRec δ) β η ≤ Filter.uniformFilter K :=
        rowFilterGenerator_le_uniformFilter A idx α (fun δ _ ↦ uRec δ)
      have hu_eq : uRec α =
          Classical.choose (exists_stratified_uniform_ultrafilter_matrix hStratF hUnifF) := by
        have hfix : uRec α = step α (fun δ _ ↦ uRec δ) := WellFounded.fix_eq IsWellOrder.wf step α
        rw [hfix]
        dsimp only [step]
        exact dite_eq_left ⟨hStratF, hUnifF⟩
      have hspec := Classical.choose_spec
        (exists_stratified_uniform_ultrafilter_matrix hStratF hUnifF)
      have hStratU : IsStratifiedUltrafilterMatrix (uRec α) := hu_eq ▸ hspec.1
      have hLeU : ∀ β η, (uRec α β η : Filter K) ≤
          rowFilterGenerator A idx α (fun δ _ ↦ uRec δ) β η := by
        rw [hu_eq]
        exact hspec.2.1
      have hUnifU : ∀ β η, (uRec α β η).IsUniform := by
        rw [hu_eq]
        exact hspec.2.2
      have hSumU : ∀ ⦃β δ : N⦄ (hβδ : β < δ) (hδα : δ < α) (η : K),
          uRec α ⟨β, hβδ.trans hδα⟩ η =
            Ultrafilter.frolikSum (uRec α ⟨δ, hδα⟩) (uRec δ ⟨β, hβδ⟩ η) :=
        fun β δ hβδ hδα η ↦
          frolikSum_eq_of_le_rowFilterGenerator hA idx hStratU hLeU hβδ hδα η
      exact ⟨hStratU, hLeU, hUnifU, hSumU⟩
  let U : ∀ α β : N, β < α → K → Set K := fun α β hβα η ↦ A (idx α ⟨β, hβα⟩) η
  let u : ∀ α β : N, β < α → K → Ultrafilter K := fun α β hβα η ↦ uRec α ⟨β, hβα⟩ η
  have hU_mem : ∀ α β (hβα : β < α) (η : K), U α β hβα η ∈ u α β hβα η :=
    fun α β hβα η ↦ (hRec α).2.1 ⟨β, hβα⟩ η
      (mem_rowFilterGenerator_self A idx α (fun δ _ ↦ uRec δ) ⟨β, hβα⟩ η)
  have hUnif : ∀ α β (hβα : β < α) (η : K), (u α β hβα η).IsUniform :=
    fun α β hβα η ↦ (hRec α).2.2.1 ⟨β, hβα⟩ η
  have hKD : ∀ α β (hβα : β < α), Ultrafilter.IsKappaDiscrete (u α β hβα) :=
    fun α β hβα ↦ (hRec α).1.isKappaDiscrete (hRec α).2.2.1 ⟨β, hβα⟩
  refine ⟨U, u, fun α ↦ (hRec α).1, fun α β hβα ↦ ?_, hUnif, hKD,
    fun α β δ hβδ hδα η ↦ (hRec α).2.2.2 hβδ hδα η, fun α β δ hβδ hδα η ↦ ?_⟩
  · exact ⟨hA.disjoint (idx α ⟨β, hβα⟩), hA.iUnion_eq_univ (idx α ⟨β, hβα⟩),
      fun η ↦ hA.card_eq (idx α ⟨β, hβα⟩) η, hU_mem α β hβα⟩
  · have hSum : u α β (hβδ.trans hδα) η =
        Ultrafilter.frolikSum (u α δ hδα) (u δ β hβδ η) :=
      (hRec α).2.2.2 hβδ hδα η
    rw [hSum]
    have hFree : ∀ ζ : K, (u α δ hδα ζ).IsFree := fun ζ ↦ (hUnif α δ hδα ζ).isFree
    exact ⟨Ultrafilter.rudinFrolikLt_frolikSum_of_isFree (hKD α δ hδα) hFree _,
      Ultrafilter.rudinKeislerLt_frolikSum_of_isFree
        ⟨U α δ hδα, hA.disjoint (idx α ⟨δ, hδα⟩), hU_mem α δ hδα⟩ hFree _⟩

/-- **Base step of the triangular array construction**: given an infinite type `K` and an
independent matrix `A` (with first row `A ξ₀`), choosing for each `η : K` a uniform ultrafilter
`u η` containing `A ξ₀ η` yields a `κ`-discrete family of uniform ultrafilters which, viewed as a
one-element row indexed by `Unit`, forms a stratified ultrafilter matrix vacuously. -/
theorem exists_base_row_rudinFrolik {I K : Type*} [Infinite K]
    {A : I → K → Set K} (hA : Set.IsIndependentMatrix A) (ξ₀ : I) :
    ∃ u : K → Ultrafilter K,
      (∀ η, (u η).IsUniform) ∧
      (∀ η, A ξ₀ η ∈ u η) ∧
      Ultrafilter.IsKappaDiscrete u ∧
      IsStratifiedUltrafilterMatrix (fun (_ : Unit) (η : K) ↦ u η) := by
  classical
  have hu : ∀ η : K, ∃ v : Ultrafilter K, v.IsUniform ∧ A ξ₀ η ∈ v := fun η ↦
    Ultrafilter.exists_isUniform_of_mem (hA.card_eq ξ₀ η)
  let u : K → Ultrafilter K := fun η ↦ (hu η).choose
  have hUnif : ∀ η, (u η).IsUniform := fun η ↦ (hu η).choose_spec.1
  have hMem : ∀ η, A ξ₀ η ∈ u η := fun η ↦ (hu η).choose_spec.2
  have hKD : Ultrafilter.IsKappaDiscrete u :=
    ⟨A ξ₀, hA.disjoint ξ₀, hA.iUnion_eq_univ ξ₀, fun η ↦ hA.card_eq ξ₀ η, hMem⟩
  have hStrat : IsStratifiedUltrafilterMatrix (fun (_ : Unit) (η : K) ↦ u η) := by
    rw [isStratifiedUltrafilterMatrix_iff]
    refine ⟨fun _ ↦ ⟨A ξ₀, hA.disjoint ξ₀, hMem⟩, fun β δ hβδ ↦ (lt_irrefl () hβδ).elim⟩
  exact ⟨u, hUnif, hMem, hKD, hStrat⟩

end TriangularConstruction

section Witnesses

private lemma natCast_lt_succ_two_pow_ord (K : Type*) [Infinite K] (n : ℕ) :
    ((n : ℕ) : Ordinal) < (Order.succ ((2 : Cardinal) ^ #K)).ord := by
  rw [Cardinal.lt_ord, Ordinal.card_nat]
  exact ((Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk K)).trans
    (Cardinal.cantor #K)).trans (Order.lt_succ _)

private noncomputable def ordPoint (K : Type*) [Infinite K] (n : ℕ) :
    ((Order.succ ((2 : Cardinal) ^ #K)).ord).ToType :=
  Ordinal.ToType.mk ⟨(n : Ordinal), natCast_lt_succ_two_pow_ord K n⟩

private lemma ordPoint_lt_ordPoint (K : Type*) [Infinite K] {m n : ℕ} (h : m < n) :
    ordPoint K m < ordPoint K n :=
  Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr h))

private lemma ordPoint_symm_val (K : Type*) [Infinite K] (n : ℕ) :
    (Ordinal.ToType.mk.symm (ordPoint K n)).1 = (n : Ordinal) := by
  simp [ordPoint]

/-- Concrete non-vacuity witness on `ℕ`: the triangular array construction yields a stratified
matrix array on `ℕ` with strict Rudin--Frolík and Rudin--Keisler steps between rows corresponding
to the concrete ordinals `0 < 1 < 2` in `((Order.succ ((2 : Cardinal.{0}) ^ #ℕ)).ord).ToType`. -/
theorem exists_triangularArray_rudinFrolik_nat :
    ∃ (u : ∀ α β : ((Order.succ ((2 : Cardinal.{0}) ^ #ℕ)).ord).ToType,
          β < α → ℕ → Ultrafilter ℕ),
      (∀ α, IsStratifiedUltrafilterMatrix
        (fun (β : {β // β < α}) (η : ℕ) ↦ u α β.1 β.2 η)) ∧
      (∀ α β (hβα : β < α), Ultrafilter.IsKappaDiscrete (u α β hβα)) ∧
      ∃ (β₀ δ₀ α₀ : ((Order.succ ((2 : Cardinal.{0}) ^ #ℕ)).ord).ToType)
        (hβδ : β₀ < δ₀) (hδα : δ₀ < α₀),
        (Ordinal.ToType.mk.symm β₀).1 = 0 ∧
        (Ordinal.ToType.mk.symm δ₀).1 = 1 ∧
        (Ordinal.ToType.mk.symm α₀).1 = 2 ∧
        ∀ η : ℕ,
          (u δ₀ β₀ hβδ η).RudinFrolikLt (u α₀ β₀ (hβδ.trans hδα) η) ∧
          (u δ₀ β₀ hβδ η).RudinKeislerLt (u α₀ β₀ (hβδ.trans hδα) η) := by
  obtain ⟨-, u, hStrat, -, -, hKD, -, hLt⟩ := exists_triangularArray_rudinFrolik ℕ
  let β₀ := ordPoint ℕ 0
  let δ₀ := ordPoint ℕ 1
  let α₀ := ordPoint ℕ 2
  have hβδ : β₀ < δ₀ := ordPoint_lt_ordPoint ℕ (by decide)
  have hδα : δ₀ < α₀ := ordPoint_lt_ordPoint ℕ (by decide)
  refine ⟨u, hStrat, hKD, β₀, δ₀, α₀, hβδ, hδα, ?_, ?_, ?_, fun η ↦ hLt α₀ β₀ δ₀ hβδ hδα η⟩
  · simpa using ordPoint_symm_val ℕ 0
  · simpa using ordPoint_symm_val ℕ 1
  · simpa using ordPoint_symm_val ℕ 2

/-- Concrete uncountable non-vacuity witness on `(ℵ₁ : Cardinal.{0}).ord.ToType`: the triangular
array construction yields a stratified matrix array on `ℵ₁` with strict Rudin--Frolík and
Rudin--Keisler steps between rows corresponding to the concrete ordinals `0 < 1 < 2`. -/
theorem exists_triangularArray_rudinFrolik_aleph1 :
    ∃ (u : ∀ α β : ((Order.succ ((2 : Cardinal.{0}) ^ #(ℵ₁ : Cardinal.{0}).ord.ToType)).ord).ToType,
          β < α → (ℵ₁ : Cardinal.{0}).ord.ToType →
            Ultrafilter (ℵ₁ : Cardinal.{0}).ord.ToType),
      (∀ α, IsStratifiedUltrafilterMatrix
        (fun (β : {β // β < α}) (η : (ℵ₁ : Cardinal.{0}).ord.ToType) ↦ u α β.1 β.2 η)) ∧
      (∀ α β (hβα : β < α), Ultrafilter.IsKappaDiscrete (u α β hβα)) ∧
      ∃ (β₀ δ₀ α₀ :
          ((Order.succ ((2 : Cardinal.{0}) ^ #(ℵ₁ : Cardinal.{0}).ord.ToType)).ord).ToType)
        (hβδ : β₀ < δ₀) (hδα : δ₀ < α₀),
        (Ordinal.ToType.mk.symm β₀).1 = 0 ∧
        (Ordinal.ToType.mk.symm δ₀).1 = 1 ∧
        (Ordinal.ToType.mk.symm α₀).1 = 2 ∧
        ∀ η : (ℵ₁ : Cardinal.{0}).ord.ToType,
          (u δ₀ β₀ hβδ η).RudinFrolikLt (u α₀ β₀ (hβδ.trans hδα) η) ∧
          (u δ₀ β₀ hβδ η).RudinKeislerLt (u α₀ β₀ (hβδ.trans hδα) η) := by
  let Ω₁ := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hinf : Infinite Ω₁ := Cardinal.infinite_iff.mpr
    (by rw [Cardinal.mk_ord_toType]; exact Cardinal.aleph0_lt_aleph_one.le)
  obtain ⟨-, u, hStrat, -, -, hKD, -, hLt⟩ := exists_triangularArray_rudinFrolik Ω₁
  let β₀ := ordPoint Ω₁ 0
  let δ₀ := ordPoint Ω₁ 1
  let α₀ := ordPoint Ω₁ 2
  have hβδ : β₀ < δ₀ := ordPoint_lt_ordPoint Ω₁ (by decide)
  have hδα : δ₀ < α₀ := ordPoint_lt_ordPoint Ω₁ (by decide)
  refine ⟨u, hStrat, hKD, β₀, δ₀, α₀, hβδ, hδα, ?_, ?_, ?_, fun η ↦ hLt α₀ β₀ δ₀ hβδ hδα η⟩
  · simpa using ordPoint_symm_val Ω₁ 0
  · simpa using ordPoint_symm_val Ω₁ 1
  · simpa using ordPoint_symm_val Ω₁ 2

end Witnesses

end Papers.arxiv_2303_14252
