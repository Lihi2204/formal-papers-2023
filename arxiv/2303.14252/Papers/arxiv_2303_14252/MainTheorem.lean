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

public import Papers.arxiv_2303_14252.Construction
public import Papers.arxiv_2303_14252.RudinFrolikOrder

/-!
# Long Chains in the Rudin--Frolík Order

This module formalizes the main chain theorems from the Abstract, Introduction, and Section 2 of
Klaas Pieter Hart, *Long chains in the Rudin--Frolík order for uncountable cardinals*
(`arXiv:2303.14252`, dated 2023-03-24).

From the triangular array of $\kappa$-discrete uniform ultrafilter families constructed in
`Papers/arxiv_2303_14252/Construction.lean`, we use an ordinal-shift reindexing `shiftOrd` on
`((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType` to extract $(2^{\#K})^+$-many pairwise
distinct chains of length $(2^{\#K})^+$ that are strictly increasing in both
`Ultrafilter.RudinFrolikLt` and `Ultrafilter.RudinKeislerLt`—and hence consist of pairwise
Rudin--Keisler inequivalent ultrafilters—while consisting entirely of uniform ultrafilters. We also
descend these chains to the induced Rudin--Frolík partial order `rudinFrolikPartialOrderOnTypes` on
the quotient `Quotient (rudinKeislerSetoid ...)` of Rudin--Keisler types from
`Papers/arxiv_2303_14252/RudinFrolikOrder.lean`, transfer the chains across
`StoneCech.ultrafilterHomeomorph` to `StoneCech K` for discrete spaces `K`, specialize to
`κ.ord.ToType` for infinite cardinals `ℵ₀ ≤ κ` and uncountable cardinals `ℵ₀ < κ`, and
instantiate concrete witnesses on `ℕ` and `(ℵ₁ : Cardinal.{0}).ord.ToType`.

## Main declarations

* `Papers.arxiv_2303_14252.shiftOrd_lt_ord`,
  `Papers.arxiv_2303_14252.shiftOrd`,
  `Papers.arxiv_2303_14252.shiftOrd_def`,
  `Papers.arxiv_2303_14252.toType_symm_shiftOrd`,
  `Papers.arxiv_2303_14252.lt_shiftOrd`,
  `Papers.arxiv_2303_14252.strictMono_shiftOrd`,
  `Papers.arxiv_2303_14252.exists_eq_shiftOrd`: order-preserving ordinal shift on
  `((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType` and the diagonalization point witnessing
  eventual coincidence across distinct rows.
* `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_family`,
  `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_family_stoneCech`: families of
  $(2^{\#K})^+$ pairwise distinct strictly $<_{\mathrm{RF}}$-increasing chains of length
  $(2^{\#K})^+$ of uniform ultrafilters on `K` (pairwise Rudin--Keisler inequivalent along each
  chain) and uniform points in `StoneCech K`.
* `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_ultrafilter`,
  `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_stoneCech`: existence of a single
  strictly $<_{\mathrm{RF}}$-increasing chain of cardinality `Order.succ (2 ^ #K)` and order type
  `(Order.succ (2 ^ #K)).ord` in `Ultrafilter K` (with pairwise Rudin--Keisler inequivalent
  elements) and `StoneCech K`.
* `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_of_aleph0_le`,
  `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_stoneCech_of_aleph0_le`: cardinal
  versions on `κ.ord.ToType` for every infinite cardinal `ℵ₀ ≤ κ`.
* `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_uncountable`,
  `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_stoneCech_uncountable`: main theorems for
  every uncountable cardinal `ℵ₀ < κ`.
* `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_on_types`,
  `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_on_types_of_aleph0_le`,
  `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_on_types_uncountable`: quotient-order
  descent of the $(2^{\#K})^+$-long and $(2^\kappa)^+$-long chains to
  `rudinFrolikPartialOrderOnTypes` on `Quotient (rudinKeislerSetoid ...)`.
* `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_aleph1`,
  `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_nat`: concrete intended-domain
  non-vacuity witnesses on `(ℵ₁ : Cardinal.{0}).ord.ToType` (length `(Order.succ (2 ^ ℵ₁)).ord`)
  and on `ℕ` (length `(Order.succ 𝔠).ord`).

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2303.14252v1`, dated 2023-03-24):
  * Abstract (lines 45--50) & Introduction (lines 60--82):
    `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_uncountable`,
    `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_stoneCech_uncountable`,
    `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_of_aleph0_le`,
    `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_stoneCech_of_aleph0_le`,
    `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_on_types_of_aleph0_le`,
    `Papers.arxiv_2303_14252.exists_rudinFrolik_chain_on_types_uncountable`.
  * Section 2 ("The main result", lines 182--190): `shiftOrd`, `lt_shiftOrd`,
    `strictMono_shiftOrd`, `exists_eq_shiftOrd`, `exists_rudinFrolik_chain_family`,
    `exists_rudinFrolik_chain_family_stoneCech`, `exists_rudinFrolik_chain_ultrafilter`,
    `exists_rudinFrolik_chain_stoneCech`, `exists_rudinFrolik_chain_on_types`.
-/

public section

namespace Papers.arxiv_2303_14252

open Function Set
open scoped Cardinal Ordinal

universe u

section OrdinalShift

private lemma aleph0_lt_succ_two_pow {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ℵ₀ < Order.succ ((2 : Cardinal.{u}) ^ κ) :=
  (hκ.trans_lt (Cardinal.cantor κ)).trans (Order.lt_succ _)

private lemma omega0_lt_succ_two_pow_ord {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Ordinal.omega0 < (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord :=
  Cardinal.omega0_lt_ord.mpr (aleph0_lt_succ_two_pow hκ)

private lemma zero_lt_succ_two_pow_ord {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    (0 : Ordinal.{u}) < (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord :=
  Ordinal.omega0_pos.trans (omega0_lt_succ_two_pow_ord hκ)

/-- For any `ℵ₀ ≤ κ` and `β, i` below `(Order.succ (2 ^ κ)).ord`, the shifted ordinal
`(b + 1) + x` remains strictly below `(Order.succ (2 ^ κ)).ord`. -/
theorem shiftOrd_lt_ord {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (β i : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) :
    ((Ordinal.ToType.mk.symm β).1 + 1) + (Ordinal.ToType.mk.symm i).1 <
      (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord := by
  have hlt : ℵ₀ < Order.succ ((2 : Cardinal.{u}) ^ κ) :=
    (hκ.trans_lt (Cardinal.cantor κ)).trans (Order.lt_succ _)
  have hadd := Ordinal.isPrincipal_add_ord hlt.le
  have h1 : (1 : Ordinal.{u}) < (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord :=
    Ordinal.one_lt_omega0.trans (Cardinal.omega0_lt_ord.mpr hlt)
  exact hadd (hadd (Ordinal.ToType.mk.symm β).2 h1) (Ordinal.ToType.mk.symm i).2

private lemma shiftOrd_mul_omega0_lt_ord {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (β : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) :
    ((Ordinal.ToType.mk.symm β).1 + 1) * Ordinal.omega0 <
      (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord := by
  have hcard : ℵ₀ ≤ Order.succ ((2 : Cardinal.{u}) ^ κ) := (aleph0_lt_succ_two_pow hκ).le
  have hadd := Ordinal.isPrincipal_add_ord hcard
  have hmul := Ordinal.isPrincipal_mul_ord hcard
  have hω : Ordinal.omega0 < (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord :=
    omega0_lt_succ_two_pow_ord hκ
  have h1 : (1 : Ordinal.{u}) < (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord :=
    Ordinal.one_lt_omega0.trans hω
  exact hmul (hadd (Ordinal.ToType.mk.symm β).2 h1) hω

/-- Order-preserving ordinal shift on `((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType`
sending `(β, i)` to the element corresponding to `(b + 1) + x`, where `b` and `x` are the
ordinals corresponding to `β` and `i`. -/
@[expose] noncomputable def shiftOrd {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (β i : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) :
    ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType :=
  Ordinal.ToType.mk
    ⟨((Ordinal.ToType.mk.symm β).1 + 1) + (Ordinal.ToType.mk.symm i).1,
      shiftOrd_lt_ord hκ β i⟩

/-- Definitional unfolding of `Papers.arxiv_2303_14252.shiftOrd`. -/
theorem shiftOrd_def {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (β i : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) :
    shiftOrd hκ β i =
      Ordinal.ToType.mk
        ⟨((Ordinal.ToType.mk.symm β).1 + 1) + (Ordinal.ToType.mk.symm i).1,
          shiftOrd_lt_ord hκ β i⟩ :=
  rfl

/-- The underlying ordinal of `Papers.arxiv_2303_14252.shiftOrd hκ β i` is `(b + 1) + x`. -/
@[simp, grind =]
theorem toType_symm_shiftOrd {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (β i : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) :
    (Ordinal.ToType.mk.symm (shiftOrd hκ β i)).1 =
      ((Ordinal.ToType.mk.symm β).1 + 1) + (Ordinal.ToType.mk.symm i).1 := by
  rw [shiftOrd_def]
  simp

/-- Every shifted ordinal `Papers.arxiv_2303_14252.shiftOrd hκ β i` is strictly larger than `β`.
-/
theorem lt_shiftOrd {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (β i : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) :
    β < shiftOrd hκ β i := by
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, ← Subtype.coe_lt_coe, toType_symm_shiftOrd]
  have h1 : (Ordinal.ToType.mk.symm β).1 < (Ordinal.ToType.mk.symm β).1 + 1 :=
    lt_add_one _
  exact h1.trans_le (le_add_of_nonneg_right zero_le)

/-- For each `β`, `Papers.arxiv_2303_14252.shiftOrd hκ β` is strictly monotone in `i`. -/
theorem strictMono_shiftOrd {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (β : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) :
    StrictMono (shiftOrd hκ β) := by
  intro i j hij
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, ← Subtype.coe_lt_coe,
    toType_symm_shiftOrd, toType_symm_shiftOrd]
  exact add_lt_add_right
    (Subtype.coe_lt_coe.mpr (Ordinal.ToType.mk.symm.lt_iff_lt.mpr hij)) _

/-- Any two rows `β₁, β₂` admit a common shift point `γ` with
`shiftOrd hκ β₁ γ = shiftOrd hκ β₂ γ`. -/
theorem exists_eq_shiftOrd {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (β₁ β₂ : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) :
    ∃ γ : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType,
      shiftOrd hκ β₁ γ = shiftOrd hκ β₂ γ := by
  let βm := max β₁ β₂
  let γ : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType :=
    Ordinal.ToType.mk
      ⟨((Ordinal.ToType.mk.symm βm).1 + 1) * Ordinal.omega0,
        shiftOrd_mul_omega0_lt_ord hκ βm⟩
  refine ⟨γ, ?_⟩
  let b₁ := (Ordinal.ToType.mk.symm β₁).1
  let b₂ := (Ordinal.ToType.mk.symm β₂).1
  let bm := (Ordinal.ToType.mk.symm βm).1
  have hb₁ : b₁ ≤ bm := Ordinal.ToType.mk.symm.le_iff_le.mpr (le_max_left β₁ β₂)
  have hb₂ : b₂ ≤ bm := Ordinal.ToType.mk.symm.le_iff_le.mpr (le_max_right β₁ β₂)
  have hγ_val : (Ordinal.ToType.mk.symm γ).1 = (bm + 1) * Ordinal.omega0 := by
    simp [γ, bm]
  have hm_eq : (bm + 1) + (bm + 1) * Ordinal.omega0 = (bm + 1) * Ordinal.omega0 := by
    calc
      (bm + 1) + (bm + 1) * Ordinal.omega0
          = (bm + 1) * 1 + (bm + 1) * Ordinal.omega0 := by rw [mul_one]
      _ = (bm + 1) * (1 + Ordinal.omega0) := by rw [mul_add]
      _ = (bm + 1) * Ordinal.omega0 := by rw [Ordinal.one_add_omega0]
  have h_squeeze : ∀ b, b ≤ bm →
      (b + 1) + (bm + 1) * Ordinal.omega0 = (bm + 1) * Ordinal.omega0 := fun b hb ↦ by
    refine le_antisymm ?_ (le_add_of_nonneg_left zero_le)
    calc
      (b + 1) + (bm + 1) * Ordinal.omega0
          ≤ (bm + 1) + (bm + 1) * Ordinal.omega0 :=
            add_le_add_left (add_le_add_left hb 1) _
      _ = (bm + 1) * Ordinal.omega0 := hm_eq
  apply Ordinal.ToType.mk.symm.injective
  apply Subtype.ext
  rw [toType_symm_shiftOrd, toType_symm_shiftOrd, hγ_val]
  change (b₁ + 1) + (bm + 1) * Ordinal.omega0 = (b₂ + 1) + (bm + 1) * Ordinal.omega0
  rw [h_squeeze b₁ hb₁, h_squeeze b₂ hb₂]

end OrdinalShift

section ChainTheorems

private lemma not_rudinKeislerEquiv_of_strictMono_rk {α K : Type*} [LinearOrder α]
    {f : α → Ultrafilter K} (hRK : ∀ i j, i < j → (f i).RudinKeislerLt (f j))
    {i j : α} (hij : i ≠ j) :
    ¬ (f i).RudinKeislerEquiv (f j) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (hRK i j hlt).not_rudinKeislerEquiv
  · exact (hij rfl).elim
  · exact fun heq ↦ (hRK j i hgt).not_rudinKeislerEquiv heq.symm

private lemma ne_chain_of_lt {K : Type u} [Infinite K]
    (u : ∀ α β : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType,
      β < α → K → Ultrafilter K)
    (hUnif : ∀ α β (hβα : β < α) (η : K), (u α β hβα η).IsUniform)
    (hKD : ∀ α β (hβα : β < α), Ultrafilter.IsKappaDiscrete (u α β hβα))
    (hSum : ∀ α β δ (hβδ : β < δ) (hδα : δ < α) (η : K),
      u α β (hβδ.trans hδα) η =
        Ultrafilter.frolikSum (u α δ hδα) (u δ β hβδ η))
    {β₁ β₂ : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType}
    (h12 : β₁ < β₂) (η₁ η₂ : K) :
    (fun i ↦ u (shiftOrd (Cardinal.aleph0_le_mk K) β₁ i) β₁
        (lt_shiftOrd (Cardinal.aleph0_le_mk K) β₁ i) η₁) ≠
      (fun i ↦ u (shiftOrd (Cardinal.aleph0_le_mk K) β₂ i) β₂
        (lt_shiftOrd (Cardinal.aleph0_le_mk K) β₂ i) η₂) := by
  intro hEq
  let hK := Cardinal.aleph0_le_mk K
  obtain ⟨γ, hγ⟩ := exists_eq_shiftOrd hK β₁ β₂
  let α := shiftOrd hK β₂ γ
  have h2α : β₂ < α := lt_shiftOrd hK β₂ γ
  have h1α : β₁ < α := h12.trans h2α
  have hLHS :
      u (shiftOrd hK β₁ γ) β₁ (lt_shiftOrd hK β₁ γ) η₁ = u α β₁ h1α η₁ := by
    have htr : ∀ (α' : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType)
        (h : β₁ < α'), α' = α → u α' β₁ h η₁ = u α β₁ h1α η₁ := by
      rintro _ _ rfl
      rfl
    exact htr (shiftOrd hK β₁ γ) (lt_shiftOrd hK β₁ γ) hγ
  have hval := congrFun hEq γ
  change u (shiftOrd hK β₁ γ) β₁ (lt_shiftOrd hK β₁ γ) η₁ = u α β₂ h2α η₂ at hval
  rw [hLHS, hSum α β₁ β₂ h12 h2α η₁, ← Ultrafilter.frolikSum_pure (u α β₂ h2α) η₂] at hval
  have huEq : u β₂ β₁ h12 η₁ = pure η₂ := (hKD α β₂ h2α).injective_frolikSum hval
  have hfree : (pure η₂ : Ultrafilter K).IsFree :=
    huEq ▸ (hUnif β₂ β₁ h12 η₁).isFree
  exact Ultrafilter.not_isFree_pure η₂ hfree

/-- **Family of $(2^{\#K})^+$ distinct long chains in `Ultrafilter K`**: for any infinite type
`K`, there exists an injective family of chains indexed by
`((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType × K`, each strictly increasing in both
`Ultrafilter.RudinFrolikLt` and `Ultrafilter.RudinKeislerLt` (hence pairwise Rudin--Keisler
inequivalent along each chain) and consisting of uniform ultrafilters on `K`. -/
theorem exists_rudinFrolik_chain_family (K : Type u) [Infinite K] :
    ∃ chain : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → K →
        ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → Ultrafilter K,
      (∀ β η i j, i < j → (chain β η i).RudinFrolikLt (chain β η j)) ∧
      (∀ β η i j, i < j → (chain β η i).RudinKeislerLt (chain β η j)) ∧
      (∀ β η i j, i ≠ j → ¬ (chain β η i).RudinKeislerEquiv (chain β η j)) ∧
      (∀ β η i, (chain β η i).IsUniform) ∧
      Function.Injective
        (fun p : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType × K ↦ chain p.1 p.2) := by
  let hK := Cardinal.aleph0_le_mk K
  obtain ⟨-, u, -, -, hUnif, hKD, hSum, hLt⟩ := exists_triangularArray_rudinFrolik K
  let chain : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → K →
      ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → Ultrafilter K :=
    fun β η i ↦ u (shiftOrd hK β i) β (lt_shiftOrd hK β i) η
  have hRK : ∀ β η i j, i < j → (chain β η i).RudinKeislerLt (chain β η j) :=
    fun β η i j hij ↦ (hLt (shiftOrd hK β j) β (shiftOrd hK β i) (lt_shiftOrd hK β i)
      (strictMono_shiftOrd hK β hij) η).2
  refine ⟨chain, ?_, hRK, fun β η _ _ hij ↦
      not_rudinKeislerEquiv_of_strictMono_rk (hRK β η) hij, ?_, ?_⟩
  · intro β η i j hij
    exact (hLt (shiftOrd hK β j) β (shiftOrd hK β i) (lt_shiftOrd hK β i)
      (strictMono_shiftOrd hK β hij) η).1
  · intro β η i
    exact hUnif (shiftOrd hK β i) β (lt_shiftOrd hK β i) η
  · rintro ⟨β₁, η₁⟩ ⟨β₂, η₂⟩ hEq
    rcases lt_trichotomy β₁ β₂ with h12 | rfl | h21
    · exact absurd hEq (ne_chain_of_lt u hUnif hKD hSum h12 η₁ η₂)
    · have hval := congrFun hEq β₁
      have hη : η₁ = η₂ := (hKD (shiftOrd hK β₁ β₁) β₁ (lt_shiftOrd hK β₁ β₁)).injective hval
      rw [hη]
    · exact absurd hEq.symm (ne_chain_of_lt u hUnif hKD hSum h21 η₂ η₁)

/-- **Family of $(2^{\#K})^+$ distinct long chains in `StoneCech K`**: for any infinite discrete
space `K`, there exists an injective family of chains indexed by
`((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType × K` in `StoneCech K`, each strictly
increasing in `StoneCech.RudinFrolikLt` (with pairwise Rudin--Keisler inequivalent underlying
ultrafilters) and consisting exclusively of uniform points. -/
theorem exists_rudinFrolik_chain_family_stoneCech (K : Type u) [Infinite K]
    [TopologicalSpace K] [DiscreteTopology K] :
    ∃ chain : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → K →
        ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → StoneCech K,
      (∀ β η i j, i < j → (chain β η i).RudinFrolikLt (chain β η j)) ∧
      (∀ β η i j, i ≠ j →
        ¬ (StoneCech.ultrafilterHomeomorph.symm (chain β η i)).RudinKeislerEquiv
          (StoneCech.ultrafilterHomeomorph.symm (chain β η j))) ∧
      (∀ β η i, (StoneCech.ultrafilterHomeomorph.symm (chain β η i)).IsUniform) ∧
      (∀ β η i (s : Set K), chain β η i ∈ closure (stoneCechUnit '' s) → #s = #K) ∧
      Function.Injective
        (fun p : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType × K ↦ chain p.1 p.2) := by
  obtain ⟨chain₀, hRF, -, hNotRK, hUnif, hInj⟩ := exists_rudinFrolik_chain_family K
  let chain : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → K →
      ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → StoneCech K :=
    fun β η i ↦ StoneCech.ultrafilterHomeomorph (chain₀ β η i)
  have hUnif' : ∀ β η i, (StoneCech.ultrafilterHomeomorph.symm (chain β η i)).IsUniform := by
    intro β η i
    dsimp only [chain]
    rw [StoneCech.ultrafilterHomeomorph.symm_apply_apply]
    exact hUnif β η i
  refine ⟨chain, ?_, ?_, hUnif', ?_, ?_⟩
  · intro β η i j hij
    exact (StoneCech.rudinFrolikLt_ultrafilterHomeomorph_iff _ _).mpr (hRF β η i j hij)
  · intro β η i j hij
    dsimp only [chain]
    rw [StoneCech.ultrafilterHomeomorph.symm_apply_apply,
      StoneCech.ultrafilterHomeomorph.symm_apply_apply]
    exact hNotRK β η i j hij
  · intro β η i s hs
    exact (Ultrafilter.isUniform_iff).mp (hUnif' β η i) s
      ((StoneCech.mem_closure_stoneCechUnit_image_iff (chain β η i) s).mp hs)
  · intro p₁ p₂ hEq
    refine hInj ?_
    ext1 i
    exact StoneCech.ultrafilterHomeomorph.injective (congrFun hEq i)

/-- **Single $(2^{\#K})^+$-long chain in `Ultrafilter K`**: for any infinite type `K`, there
exists a strictly `<_{\mathrm{RF}}`-increasing (and `<_{\mathrm{RK}}`-increasing, hence pairwise
Rudin--Keisler inequivalent) chain `f` of uniform ultrafilters on `K` indexed by
`((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType`, which has cardinality `Order.succ (2 ^ #K)`
and order type `(Order.succ (2 ^ #K)).ord`. -/
theorem exists_rudinFrolik_chain_ultrafilter (K : Type u) [Infinite K] :
    ∃ f : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → Ultrafilter K,
      (∀ i j, i < j → (f i).RudinFrolikLt (f j)) ∧
      (∀ i j, i < j → (f i).RudinKeislerLt (f j)) ∧
      (∀ i j, i ≠ j → ¬ (f i).RudinKeislerEquiv (f j)) ∧
      (∀ i, (f i).IsUniform) ∧
      #(((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType) =
        Order.succ ((2 : Cardinal.{u}) ^ #K) ∧
      Ordinal.type ((· < ·) : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType →
        ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → Prop) =
        (Order.succ ((2 : Cardinal.{u}) ^ #K)).ord := by
  obtain ⟨chain, hRF, hRK, hNotRK, hUnif, -⟩ := exists_rudinFrolik_chain_family K
  obtain ⟨η₀⟩ := Infinite.nonempty K
  let β₀ : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType :=
    Ordinal.ToType.mk ⟨0, zero_lt_succ_two_pow_ord (Cardinal.aleph0_le_mk K)⟩
  exact ⟨chain β₀ η₀, hRF β₀ η₀, hRK β₀ η₀, hNotRK β₀ η₀, hUnif β₀ η₀,
    Cardinal.mk_ord_toType _, Ordinal.type_toType _⟩

/-- **Single $(2^{\#K})^+$-long chain in `StoneCech K`**: for any infinite discrete space `K`,
there exists a strictly `<_{\mathrm{RF}}`-increasing chain `f` in `StoneCech K` of uniform points
(with pairwise Rudin--Keisler inequivalent underlying ultrafilters) indexed by
`((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType`, which has cardinality `Order.succ (2 ^ #K)`
and order type `(Order.succ (2 ^ #K)).ord`. -/
theorem exists_rudinFrolik_chain_stoneCech (K : Type u) [Infinite K]
    [TopologicalSpace K] [DiscreteTopology K] :
    ∃ f : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → StoneCech K,
      (∀ i j, i < j → (f i).RudinFrolikLt (f j)) ∧
      (∀ i j, i ≠ j →
        ¬ (StoneCech.ultrafilterHomeomorph.symm (f i)).RudinKeislerEquiv
          (StoneCech.ultrafilterHomeomorph.symm (f j))) ∧
      (∀ i, (StoneCech.ultrafilterHomeomorph.symm (f i)).IsUniform) ∧
      (∀ i (s : Set K), f i ∈ closure (stoneCechUnit '' s) → #s = #K) ∧
      #(((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType) =
        Order.succ ((2 : Cardinal.{u}) ^ #K) ∧
      Ordinal.type ((· < ·) : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType →
        ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → Prop) =
        (Order.succ ((2 : Cardinal.{u}) ^ #K)).ord := by
  obtain ⟨chain, hRF, hNotRK, hUnif, hClos, -⟩ := exists_rudinFrolik_chain_family_stoneCech K
  obtain ⟨η₀⟩ := Infinite.nonempty K
  let β₀ : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType :=
    Ordinal.ToType.mk ⟨0, zero_lt_succ_two_pow_ord (Cardinal.aleph0_le_mk K)⟩
  exact ⟨chain β₀ η₀, hRF β₀ η₀, hNotRK β₀ η₀, hUnif β₀ η₀, hClos β₀ η₀,
    Cardinal.mk_ord_toType _, Ordinal.type_toType _⟩

private theorem chain_family_of_card_eq {K : Type u} [Infinite K] {κ : Cardinal.{u}}
    (hcard : #K = κ) :
    ∃ chain : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → K →
        ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → Ultrafilter K,
      (∀ β η i j, i < j → (chain β η i).RudinFrolikLt (chain β η j)) ∧
      (∀ β η i j, i < j → (chain β η i).RudinKeislerLt (chain β η j)) ∧
      (∀ β η i j, i ≠ j → ¬ (chain β η i).RudinKeislerEquiv (chain β η j)) ∧
      (∀ β η i, (chain β η i).IsUniform) ∧
      Function.Injective
        (fun p : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType × K ↦ chain p.1 p.2) := by
  subst hcard
  exact exists_rudinFrolik_chain_family K

private theorem chain_ultrafilter_of_two_pow_eq {K : Type u} [Infinite K] {μ : Cardinal.{u}}
    (hcard : (2 : Cardinal.{u}) ^ #K = μ) :
    ∃ f : ((Order.succ μ).ord).ToType → Ultrafilter K,
      (∀ i j, i < j → (f i).RudinFrolikLt (f j)) ∧
      (∀ i j, i < j → (f i).RudinKeislerLt (f j)) ∧
      (∀ i j, i ≠ j → ¬ (f i).RudinKeislerEquiv (f j)) ∧
      (∀ i, (f i).IsUniform) ∧
      #(((Order.succ μ).ord).ToType) = Order.succ μ ∧
      Ordinal.type ((· < ·) : ((Order.succ μ).ord).ToType →
        ((Order.succ μ).ord).ToType → Prop) = (Order.succ μ).ord := by
  subst hcard
  exact exists_rudinFrolik_chain_ultrafilter K

private theorem chain_family_stoneCech_of_card_eq {K : Type u} [Infinite K]
    [TopologicalSpace K] [DiscreteTopology K] {κ : Cardinal.{u}} (hcard : #K = κ) :
    ∃ chain : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → K →
        ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → StoneCech K,
      (∀ β η i j, i < j → (chain β η i).RudinFrolikLt (chain β η j)) ∧
      (∀ β η i j, i ≠ j →
        ¬ (StoneCech.ultrafilterHomeomorph.symm (chain β η i)).RudinKeislerEquiv
          (StoneCech.ultrafilterHomeomorph.symm (chain β η j))) ∧
      (∀ β η i, (StoneCech.ultrafilterHomeomorph.symm (chain β η i)).IsUniform) ∧
      (∀ β η i (s : Set K), chain β η i ∈ closure (stoneCechUnit '' s) → #s = κ) ∧
      Function.Injective
        (fun p : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType × K ↦ chain p.1 p.2) := by
  subst hcard
  exact exists_rudinFrolik_chain_family_stoneCech K

private theorem chain_stoneCech_of_card_eq {K : Type u} [Infinite K]
    [TopologicalSpace K] [DiscreteTopology K] {κ μ : Cardinal.{u}}
    (hK : #K = κ) (hμ : (2 : Cardinal.{u}) ^ #K = μ) :
    ∃ f : ((Order.succ μ).ord).ToType → StoneCech K,
      (∀ i j, i < j → (f i).RudinFrolikLt (f j)) ∧
      (∀ i j, i ≠ j →
        ¬ (StoneCech.ultrafilterHomeomorph.symm (f i)).RudinKeislerEquiv
          (StoneCech.ultrafilterHomeomorph.symm (f j))) ∧
      (∀ i, (StoneCech.ultrafilterHomeomorph.symm (f i)).IsUniform) ∧
      (∀ i (s : Set K), f i ∈ closure (stoneCechUnit '' s) → #s = κ) ∧
      #(((Order.succ μ).ord).ToType) = Order.succ μ ∧
      Ordinal.type ((· < ·) : ((Order.succ μ).ord).ToType →
        ((Order.succ μ).ord).ToType → Prop) = (Order.succ μ).ord := by
  subst hK
  subst hμ
  exact exists_rudinFrolik_chain_stoneCech K

/-- **Chains of length `(2^κ)^+` in `Ultrafilter κ.ord.ToType` for `ℵ₀ ≤ κ`**: for any infinite
cardinal `κ`, `#κ.ord.ToType = κ` and there exist both an injective family of `(2^κ)^+ × κ`
chains and a strictly `<_{\mathrm{RF}}`-increasing (and `<_{\mathrm{RK}}`-increasing, hence
pairwise Rudin--Keisler inequivalent) chain of uniform ultrafilters on `κ.ord.ToType` of
cardinality `Order.succ (2 ^ κ)` and order type `(Order.succ (2 ^ κ)).ord`. -/
theorem exists_rudinFrolik_chain_of_aleph0_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    #κ.ord.ToType = κ ∧
      (∃ chain : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → κ.ord.ToType →
          ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → Ultrafilter κ.ord.ToType,
        (∀ β η i j, i < j → (chain β η i).RudinFrolikLt (chain β η j)) ∧
        (∀ β η i j, i < j → (chain β η i).RudinKeislerLt (chain β η j)) ∧
        (∀ β η i j, i ≠ j → ¬ (chain β η i).RudinKeislerEquiv (chain β η j)) ∧
        (∀ β η i, (chain β η i).IsUniform) ∧
        Function.Injective
          (fun p : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType × κ.ord.ToType ↦
            chain p.1 p.2)) ∧
      (∃ f : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → Ultrafilter κ.ord.ToType,
        (∀ i j, i < j → (f i).RudinFrolikLt (f j)) ∧
        (∀ i j, i < j → (f i).RudinKeislerLt (f j)) ∧
        (∀ i j, i ≠ j → ¬ (f i).RudinKeislerEquiv (f j)) ∧
        (∀ i, (f i).IsUniform) ∧
        #(((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) =
          Order.succ ((2 : Cardinal.{u}) ^ κ) ∧
        Ordinal.type ((· < ·) : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType →
          ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → Prop) =
          (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord) := by
  have hcard : #κ.ord.ToType = κ := Cardinal.mk_ord_toType κ
  have hinf : Infinite κ.ord.ToType := Cardinal.infinite_iff.mpr (hκ.trans_eq hcard.symm)
  exact ⟨hcard, chain_family_of_card_eq hcard,
    chain_ultrafilter_of_two_pow_eq (congrArg (2 ^ ·) hcard)⟩

/-- **Chains of length `(2^κ)^+` in `StoneCech κ.ord.ToType` for `ℵ₀ ≤ κ`**: for any infinite
cardinal `κ` and the discrete topology `⊥` on `κ.ord.ToType`, `#κ.ord.ToType = κ` and there exist
both an injective family of `(2^κ)^+ × κ` chains and a strictly `<_{\mathrm{RF}}`-increasing
chain of uniform points in `StoneCech κ.ord.ToType` of cardinality `Order.succ (2 ^ κ)` and order
type `(Order.succ (2 ^ κ)).ord`. -/
theorem exists_rudinFrolik_chain_stoneCech_of_aleph0_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    let _ : TopologicalSpace κ.ord.ToType := ⊥
    let _ : DiscreteTopology κ.ord.ToType := discreteTopology_bot κ.ord.ToType
    #κ.ord.ToType = κ ∧
      (∃ chain : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → κ.ord.ToType →
          ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → StoneCech κ.ord.ToType,
        (∀ β η i j, i < j → (chain β η i).RudinFrolikLt (chain β η j)) ∧
        (∀ β η i j, i ≠ j →
          ¬ (StoneCech.ultrafilterHomeomorph.symm (chain β η i)).RudinKeislerEquiv
            (StoneCech.ultrafilterHomeomorph.symm (chain β η j))) ∧
        (∀ β η i, (StoneCech.ultrafilterHomeomorph.symm (chain β η i)).IsUniform) ∧
        (∀ β η i (s : Set κ.ord.ToType),
          chain β η i ∈ closure (stoneCechUnit '' s) → #s = κ) ∧
        Function.Injective
          (fun p : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType × κ.ord.ToType ↦
            chain p.1 p.2)) ∧
      (∃ f : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → StoneCech κ.ord.ToType,
        (∀ i j, i < j → (f i).RudinFrolikLt (f j)) ∧
        (∀ i j, i ≠ j →
          ¬ (StoneCech.ultrafilterHomeomorph.symm (f i)).RudinKeislerEquiv
            (StoneCech.ultrafilterHomeomorph.symm (f j))) ∧
        (∀ i, (StoneCech.ultrafilterHomeomorph.symm (f i)).IsUniform) ∧
        (∀ i (s : Set κ.ord.ToType), f i ∈ closure (stoneCechUnit '' s) → #s = κ) ∧
        #(((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) =
          Order.succ ((2 : Cardinal.{u}) ^ κ) ∧
        Ordinal.type ((· < ·) : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType →
          ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → Prop) =
          (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord) := by
  let _ : TopologicalSpace κ.ord.ToType := ⊥
  let _ : DiscreteTopology κ.ord.ToType := discreteTopology_bot κ.ord.ToType
  have hcard : #κ.ord.ToType = κ := Cardinal.mk_ord_toType κ
  have hinf : Infinite κ.ord.ToType := Cardinal.infinite_iff.mpr (hκ.trans_eq hcard.symm)
  exact ⟨hcard, chain_family_stoneCech_of_card_eq hcard,
    chain_stoneCech_of_card_eq hcard (congrArg (2 ^ ·) hcard)⟩

/-- **Main theorem for uncountable cardinals in `Ultrafilter`**: given any uncountable cardinal
`ℵ₀ < κ`, there exist both an injective family of `(2^κ)^+ × κ` chains and a strictly
`<_{\mathrm{RF}}`-increasing (and `<_{\mathrm{RK}}`-increasing, hence pairwise Rudin--Keisler
inequivalent) chain of uniform ultrafilters on `κ.ord.ToType` of cardinality `Order.succ (2 ^ κ)`
and order type `(Order.succ (2 ^ κ)).ord`. -/
theorem exists_rudinFrolik_chain_uncountable {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    #κ.ord.ToType = κ ∧
      (∃ chain : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → κ.ord.ToType →
          ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → Ultrafilter κ.ord.ToType,
        (∀ β η i j, i < j → (chain β η i).RudinFrolikLt (chain β η j)) ∧
        (∀ β η i j, i < j → (chain β η i).RudinKeislerLt (chain β η j)) ∧
        (∀ β η i j, i ≠ j → ¬ (chain β η i).RudinKeislerEquiv (chain β η j)) ∧
        (∀ β η i, (chain β η i).IsUniform) ∧
        Function.Injective
          (fun p : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType × κ.ord.ToType ↦
            chain p.1 p.2)) ∧
      (∃ f : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → Ultrafilter κ.ord.ToType,
        (∀ i j, i < j → (f i).RudinFrolikLt (f j)) ∧
        (∀ i j, i < j → (f i).RudinKeislerLt (f j)) ∧
        (∀ i j, i ≠ j → ¬ (f i).RudinKeislerEquiv (f j)) ∧
        (∀ i, (f i).IsUniform) ∧
        #(((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) =
          Order.succ ((2 : Cardinal.{u}) ^ κ) ∧
        Ordinal.type ((· < ·) : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType →
          ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → Prop) =
          (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord) :=
  exists_rudinFrolik_chain_of_aleph0_le hκ.le

/-- **Main theorem for uncountable cardinals in `StoneCech`**: given any uncountable cardinal
`ℵ₀ < κ` and the discrete topology `⊥` on `κ.ord.ToType`, there exist both an injective family of
`(2^κ)^+ × κ` chains and a strictly `<_{\mathrm{RF}}`-increasing chain of uniform points in
`StoneCech κ.ord.ToType` of cardinality `Order.succ (2 ^ κ)` and order type
`(Order.succ (2 ^ κ)).ord`. -/
theorem exists_rudinFrolik_chain_stoneCech_uncountable {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    let _ : TopologicalSpace κ.ord.ToType := ⊥
    let _ : DiscreteTopology κ.ord.ToType := discreteTopology_bot κ.ord.ToType
    #κ.ord.ToType = κ ∧
      (∃ chain : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → κ.ord.ToType →
          ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → StoneCech κ.ord.ToType,
        (∀ β η i j, i < j → (chain β η i).RudinFrolikLt (chain β η j)) ∧
        (∀ β η i j, i ≠ j →
          ¬ (StoneCech.ultrafilterHomeomorph.symm (chain β η i)).RudinKeislerEquiv
            (StoneCech.ultrafilterHomeomorph.symm (chain β η j))) ∧
        (∀ β η i, (StoneCech.ultrafilterHomeomorph.symm (chain β η i)).IsUniform) ∧
        (∀ β η i (s : Set κ.ord.ToType),
          chain β η i ∈ closure (stoneCechUnit '' s) → #s = κ) ∧
        Function.Injective
          (fun p : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType × κ.ord.ToType ↦
            chain p.1 p.2)) ∧
      (∃ f : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → StoneCech κ.ord.ToType,
        (∀ i j, i < j → (f i).RudinFrolikLt (f j)) ∧
        (∀ i j, i ≠ j →
          ¬ (StoneCech.ultrafilterHomeomorph.symm (f i)).RudinKeislerEquiv
            (StoneCech.ultrafilterHomeomorph.symm (f j))) ∧
        (∀ i, (StoneCech.ultrafilterHomeomorph.symm (f i)).IsUniform) ∧
        (∀ i (s : Set κ.ord.ToType), f i ∈ closure (stoneCechUnit '' s) → #s = κ) ∧
        #(((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) =
          Order.succ ((2 : Cardinal.{u}) ^ κ) ∧
        Ordinal.type ((· < ·) : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType →
          ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → Prop) =
          (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord) :=
  exists_rudinFrolik_chain_stoneCech_of_aleph0_le hκ.le

/-- **Descent to Rudin--Keisler types (`Quotient (rudinKeislerSetoid K)`)**: for any infinite
type `K`, the `(2 ^ #K)^+`-long strictly `<_{\mathrm{RF}}`-increasing chain descends to a strictly
monotone chain in the induced partial order `rudinFrolikPartialOrderOnTypes K` on Rudin--Keisler
types, consisting of types of uniform ultrafilters on `K`. -/
theorem exists_rudinFrolik_chain_on_types (K : Type u) [Infinite K] :
    let _ : PartialOrder (Quotient (rudinKeislerSetoid K)) := rudinFrolikPartialOrderOnTypes K
    ∃ f : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → Quotient (rudinKeislerSetoid K),
      StrictMono f ∧
      (∀ i, ∃ u : Ultrafilter K, u.IsUniform ∧ f i = Quotient.mk (rudinKeislerSetoid K) u) ∧
      #(((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType) =
        Order.succ ((2 : Cardinal.{u}) ^ #K) ∧
      Ordinal.type ((· < ·) : ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType →
        ((Order.succ ((2 : Cardinal.{u}) ^ #K)).ord).ToType → Prop) =
        (Order.succ ((2 : Cardinal.{u}) ^ #K)).ord := by
  obtain ⟨f₀, hRF, -, -, hUnif, hCard, hType⟩ := exists_rudinFrolik_chain_ultrafilter K
  let _ : PartialOrder (Quotient (rudinKeislerSetoid K)) := rudinFrolikPartialOrderOnTypes K
  refine ⟨fun i ↦ Quotient.mk (rudinKeislerSetoid K) (f₀ i), ?_, ?_, hCard, hType⟩
  · intro i j hij
    exact (rudinFrolikPartialOrderOnTypes_lt_iff (f₀ i) (f₀ j)).mpr (hRF i j hij)
  · intro i
    exact ⟨f₀ i, hUnif i, rfl⟩

/-- **Descent to Rudin--Keisler types for `ℵ₀ ≤ κ`**: for every infinite cardinal `κ`,
`#κ.ord.ToType = κ` and the `(2^κ)^+`-long chain descends to a strictly monotone chain in
`rudinFrolikPartialOrderOnTypes κ.ord.ToType` on `Quotient (rudinKeislerSetoid κ.ord.ToType)`
consisting of types of uniform ultrafilters. -/
theorem exists_rudinFrolik_chain_on_types_of_aleph0_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    let _ : Infinite κ.ord.ToType :=
      Cardinal.infinite_iff.mpr (hκ.trans_eq (Cardinal.mk_ord_toType κ).symm)
    let _ : PartialOrder (Quotient (rudinKeislerSetoid κ.ord.ToType)) :=
      rudinFrolikPartialOrderOnTypes κ.ord.ToType
    #κ.ord.ToType = κ ∧
      ∃ f : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType →
          Quotient (rudinKeislerSetoid κ.ord.ToType),
        StrictMono f ∧
        (∀ i, ∃ u : Ultrafilter κ.ord.ToType,
          u.IsUniform ∧ f i = Quotient.mk (rudinKeislerSetoid κ.ord.ToType) u) ∧
        #(((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) =
          Order.succ ((2 : Cardinal.{u}) ^ κ) ∧
        Ordinal.type ((· < ·) : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType →
          ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → Prop) =
          (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord := by
  have hcard : #κ.ord.ToType = κ := Cardinal.mk_ord_toType κ
  let _ : Infinite κ.ord.ToType := Cardinal.infinite_iff.mpr (hκ.trans_eq hcard.symm)
  let _ : PartialOrder (Quotient (rudinKeislerSetoid κ.ord.ToType)) :=
    rudinFrolikPartialOrderOnTypes κ.ord.ToType
  have hdesc :
      ∃ f : ((Order.succ ((2 : Cardinal.{u}) ^ #κ.ord.ToType)).ord).ToType →
          Quotient (rudinKeislerSetoid κ.ord.ToType),
        StrictMono f ∧
        (∀ i, ∃ u : Ultrafilter κ.ord.ToType,
          u.IsUniform ∧ f i = Quotient.mk (rudinKeislerSetoid κ.ord.ToType) u) ∧
        #(((Order.succ ((2 : Cardinal.{u}) ^ #κ.ord.ToType)).ord).ToType) =
          Order.succ ((2 : Cardinal.{u}) ^ #κ.ord.ToType) ∧
        Ordinal.type ((· < ·) : ((Order.succ ((2 : Cardinal.{u}) ^ #κ.ord.ToType)).ord).ToType →
          ((Order.succ ((2 : Cardinal.{u}) ^ #κ.ord.ToType)).ord).ToType → Prop) =
          (Order.succ ((2 : Cardinal.{u}) ^ #κ.ord.ToType)).ord :=
    exists_rudinFrolik_chain_on_types κ.ord.ToType
  rw [hcard] at hdesc
  exact ⟨hcard, hdesc⟩

/-- **Descent to Rudin--Keisler types for uncountable `κ`**: for every uncountable cardinal
`ℵ₀ < κ`, `#κ.ord.ToType = κ` and the `(2^κ)^+`-long chain descends to a strictly monotone chain
in `rudinFrolikPartialOrderOnTypes κ.ord.ToType` on `Quotient (rudinKeislerSetoid κ.ord.ToType)`
consisting of types of uniform ultrafilters. -/
theorem exists_rudinFrolik_chain_on_types_uncountable {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    let _ : Infinite κ.ord.ToType :=
      Cardinal.infinite_iff.mpr (hκ.le.trans_eq (Cardinal.mk_ord_toType κ).symm)
    let _ : PartialOrder (Quotient (rudinKeislerSetoid κ.ord.ToType)) :=
      rudinFrolikPartialOrderOnTypes κ.ord.ToType
    #κ.ord.ToType = κ ∧
      ∃ f : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType →
          Quotient (rudinKeislerSetoid κ.ord.ToType),
        StrictMono f ∧
        (∀ i, ∃ u : Ultrafilter κ.ord.ToType,
          u.IsUniform ∧ f i = Quotient.mk (rudinKeislerSetoid κ.ord.ToType) u) ∧
        #(((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType) =
          Order.succ ((2 : Cardinal.{u}) ^ κ) ∧
        Ordinal.type ((· < ·) : ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType →
          ((Order.succ ((2 : Cardinal.{u}) ^ κ)).ord).ToType → Prop) =
          (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord :=
  exists_rudinFrolik_chain_on_types_of_aleph0_le hκ.le

end ChainTheorems

section Witnesses

/-- Concrete uncountable witness at `ℵ₁`: both `Ultrafilter (ℵ₁ : Cardinal.{0}).ord.ToType` and
`StoneCech (ℵ₁ : Cardinal.{0}).ord.ToType` (with discrete topology `⊥`) contain a strictly
`<_{\mathrm{RF}}`-increasing chain of length `(Order.succ (2 ^ ℵ₁)).ord` of uniform ultrafilters
and uniform points. -/
theorem exists_rudinFrolik_chain_aleph1 :
    (∃ f : ((Order.succ ((2 : Cardinal.{0}) ^ ℵ₁)).ord).ToType →
        Ultrafilter (ℵ₁ : Cardinal.{0}).ord.ToType,
      (∀ i j, i < j → (f i).RudinFrolikLt (f j)) ∧
      (∀ i j, i < j → (f i).RudinKeislerLt (f j)) ∧
      (∀ i j, i ≠ j → ¬ (f i).RudinKeislerEquiv (f j)) ∧
      (∀ i, (f i).IsUniform) ∧
      Ordinal.type ((· < ·) : ((Order.succ ((2 : Cardinal.{0}) ^ ℵ₁)).ord).ToType →
        ((Order.succ ((2 : Cardinal.{0}) ^ ℵ₁)).ord).ToType → Prop) =
        (Order.succ ((2 : Cardinal.{0}) ^ ℵ₁)).ord) ∧
    (let _ : TopologicalSpace (ℵ₁ : Cardinal.{0}).ord.ToType := ⊥
     let _ : DiscreteTopology (ℵ₁ : Cardinal.{0}).ord.ToType :=
       discreteTopology_bot (ℵ₁ : Cardinal.{0}).ord.ToType
     ∃ g : ((Order.succ ((2 : Cardinal.{0}) ^ ℵ₁)).ord).ToType →
         StoneCech (ℵ₁ : Cardinal.{0}).ord.ToType,
       (∀ i j, i < j → (g i).RudinFrolikLt (g j)) ∧
       (∀ i j, i ≠ j →
         ¬ (StoneCech.ultrafilterHomeomorph.symm (g i)).RudinKeislerEquiv
           (StoneCech.ultrafilterHomeomorph.symm (g j))) ∧
       (∀ i, (StoneCech.ultrafilterHomeomorph.symm (g i)).IsUniform) ∧
       (∀ i (s : Set (ℵ₁ : Cardinal.{0}).ord.ToType),
         g i ∈ closure (stoneCechUnit '' s) → #s = ℵ₁) ∧
       Ordinal.type ((· < ·) : ((Order.succ ((2 : Cardinal.{0}) ^ ℵ₁)).ord).ToType →
         ((Order.succ ((2 : Cardinal.{0}) ^ ℵ₁)).ord).ToType → Prop) =
         (Order.succ ((2 : Cardinal.{0}) ^ ℵ₁)).ord) := by
  obtain ⟨-, -, f, hRF, hRK, hNotRK, hUnif, -, hType⟩ :=
    exists_rudinFrolik_chain_uncountable Cardinal.aleph0_lt_aleph_one
  refine ⟨⟨f, hRF, hRK, hNotRK, hUnif, hType⟩, ?_⟩
  let _ : TopologicalSpace (ℵ₁ : Cardinal.{0}).ord.ToType := ⊥
  let _ : DiscreteTopology (ℵ₁ : Cardinal.{0}).ord.ToType :=
    discreteTopology_bot (ℵ₁ : Cardinal.{0}).ord.ToType
  obtain ⟨-, -, g, hRFg, hNotRKg, hUnifg, hClosg, -, hTypeg⟩ :=
    exists_rudinFrolik_chain_stoneCech_uncountable Cardinal.aleph0_lt_aleph_one
  exact ⟨g, hRFg, hNotRKg, hUnifg, hClosg, hTypeg⟩

/-- Concrete countable witness on `ℕ`: both `Ultrafilter ℕ` and `StoneCech ℕ` contain a strictly
`<_{\mathrm{RF}}`-increasing chain of length `(Order.succ 𝔠).ord` of uniform ultrafilters and
uniform points. -/
theorem exists_rudinFrolik_chain_nat :
    (∃ f : ((Order.succ (𝔠 : Cardinal.{0})).ord).ToType → Ultrafilter ℕ,
      (∀ i j, i < j → (f i).RudinFrolikLt (f j)) ∧
      (∀ i j, i < j → (f i).RudinKeislerLt (f j)) ∧
      (∀ i j, i ≠ j → ¬ (f i).RudinKeislerEquiv (f j)) ∧
      (∀ i, (f i).IsUniform) ∧
      #(((Order.succ (𝔠 : Cardinal.{0})).ord).ToType) = Order.succ (𝔠 : Cardinal.{0}) ∧
      Ordinal.type ((· < ·) : ((Order.succ (𝔠 : Cardinal.{0})).ord).ToType →
        ((Order.succ (𝔠 : Cardinal.{0})).ord).ToType → Prop) =
        (Order.succ (𝔠 : Cardinal.{0})).ord) ∧
    (∃ g : ((Order.succ (𝔠 : Cardinal.{0})).ord).ToType → StoneCech ℕ,
      (∀ i j, i < j → (g i).RudinFrolikLt (g j)) ∧
      (∀ i j, i ≠ j →
        ¬ (StoneCech.ultrafilterHomeomorph.symm (g i)).RudinKeislerEquiv
          (StoneCech.ultrafilterHomeomorph.symm (g j))) ∧
      (∀ i, (StoneCech.ultrafilterHomeomorph.symm (g i)).IsUniform) ∧
      (∀ i (s : Set ℕ), g i ∈ closure (stoneCechUnit '' s) → #s = ℵ₀) ∧
      #(((Order.succ (𝔠 : Cardinal.{0})).ord).ToType) = Order.succ (𝔠 : Cardinal.{0}) ∧
      Ordinal.type ((· < ·) : ((Order.succ (𝔠 : Cardinal.{0})).ord).ToType →
        ((Order.succ (𝔠 : Cardinal.{0})).ord).ToType → Prop) =
        (Order.succ (𝔠 : Cardinal.{0})).ord) := by
  have h2pow : (2 : Cardinal.{0}) ^ #ℕ = 𝔠 := by
    rw [Cardinal.mk_nat, Cardinal.two_power_aleph0]
  exact ⟨chain_ultrafilter_of_two_pow_eq h2pow,
    chain_stoneCech_of_card_eq Cardinal.mk_nat h2pow⟩

end Witnesses

end Papers.arxiv_2303_14252
