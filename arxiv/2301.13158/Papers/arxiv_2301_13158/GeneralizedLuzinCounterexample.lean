module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Tsaban, "Selection principles and
   proofs from the Book", arXiv:2301.13158, https://arxiv.org/abs/2301.13158v1, DOI:
   https://doi.org/10.4153/S0008439523000905. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13158.TransfiniteMengerGame
public import PaperLib.Topology.SelectionPrinciples.ContinuumCardinals
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Separation.Regular
import TauCeti.Topology.Baire.Perfect

/-!
# Generalized Luzin Counterexample to Transfinite Menger Characterizations without Cardinal Closure

Set-theoretic consistency counterexample showing that without the cardinal-exponentiation closure
hypothesis $\forall \mu < w(X), w(X)^\mu \le w(X)$, both Theorem 4.4 (`\label{thm:Mgame2}`,
`23-01-30BookPfsII.tex:849-853`) and its almost-Menger analogue (`23-01-30BookPfsII.tex:932`)
fail even for regular spaces under $\mathrm{MA}(\aleph_1) + (\mathfrak{c} = \aleph_2)$.

Assuming `Cardinal.MartinsAxiom (Cardinal.aleph 1)` and `Cardinal.continuum = Cardinal.aleph 2`,
we construct by transfinite recursion a generalized Luzin set $L \subseteq \mathbb{R}$ of
cardinality $\aleph_2$ disjoint from $\mathbb{Q}$, meeting every nonempty rational open interval,
and intersecting every closed nowhere dense subset of $\mathbb{R}$ in at most $\aleph_1$ points.
The topological sum $X = L \oplus \omega_1$ (with the discrete topology on $\omega_1$) is regular
of weight $w(X) = \aleph_1$, gives Bob a winning strategy in
$\mathsf{G}_{\mathrm{fin}}^{\omega_1}(\mathcal{O}(X), \mathcal{O}(X))$ (and hence in
$\mathsf{G}_{\mathrm{fin}}^{\omega_1}(\mathcal{O}(X), \overline{\mathcal{O}}(X))$), yet cannot be
covered by at most $\aleph_1$ compact or relatively almost compact subsets.

## Main declarations

- `exists_generalizedLuzinSet_of_martinsAxiom`: existence of a generalized Luzin set
  $L \subseteq \mathbb{R}$ of size $\aleph_2$ avoiding $\mathbb{Q}$, meeting every nonempty
  rational open interval, and having $\le \aleph_1$ intersection with every closed nowhere dense
  set (and hence with every compact subset of $L$).
- `exists_regularSpace_weight_alephOne_bobWinningStrategyOrd_not_compact_union`: combined
  consistency counterexample on $X = L \oplus \omega_1$.
- `not_forall_regularSpace_bobWinningStrategyOrd_compact_union_of_martinsAxiom` and its
  almost-Menger counterpart: refutations of Theorem 4.4 and its
  almost-Menger analogue (`23-01-30BookPfsII.tex:932`) without cardinal-power closure under
  $\mathrm{MA}(\aleph_1) + (\mathfrak{c} = \aleph_2)$.
-/

public section

namespace Papers.arxiv_2301_13158

open Set Topology TopologicalSpace
open scoped Cardinal Ordinal

/-! ### Cardinality of closed nowhere dense sets and meager-avoidance inside open sets -/

section MeagerAvoidance

private lemma card_closedNowhereDense_real_le_alephTwo
    (hc : Cardinal.continuum.{0} = Cardinal.aleph.{0} 2) :
    #{F : Set ℝ | IsClosed F ∧ IsNowhereDense F} ≤ Cardinal.aleph.{0} 2 := by
  classical
  obtain ⟨ℬ, hℬcnt, -, hℬ⟩ := TopologicalSpace.exists_countable_basis ℝ
  have hcntB : Countable ↥ℬ := hℬcnt.to_subtype
  let φ : {F : Set ℝ | IsClosed F ∧ IsNowhereDense F} → Set ↥ℬ :=
    fun F ↦ {B : ↥ℬ | (B : Set ℝ) ⊆ F.1ᶜ}
  have hinj : Function.Injective φ := by
    intro F₁ F₂ heq
    apply Subtype.ext
    rw [← compl_inj_iff]
    ext x
    constructor
    · intro hx
      obtain ⟨B, hBℬ, hxB, hBsub⟩ := hℬ.exists_subset_of_mem_open hx F₁.2.1.isOpen_compl
      have hmem : (⟨B, hBℬ⟩ : ↥ℬ) ∈ φ F₁ := hBsub
      rw [heq] at hmem
      exact hmem hxB
    · intro hx
      obtain ⟨B, hBℬ, hxB, hBsub⟩ := hℬ.exists_subset_of_mem_open hx F₂.2.1.isOpen_compl
      have hmem : (⟨B, hBℬ⟩ : ↥ℬ) ∈ φ F₂ := hBsub
      rw [← heq] at hmem
      exact hmem hxB
  calc
    #{F : Set ℝ | IsClosed F ∧ IsNowhereDense F}
        ≤ #(Set ↥ℬ) := Cardinal.mk_le_of_injective hinj
    _ = 2 ^ #↥ℬ := Cardinal.mk_set
    _ ≤ 2 ^ Cardinal.aleph0.{0} :=
      Cardinal.power_le_power_left (by norm_num) (Cardinal.mk_le_aleph0_iff.mpr hcntB)
    _ = Cardinal.continuum.{0} := Cardinal.two_power_aleph0
    _ = Cardinal.aleph.{0} 2 := hc

private lemma exists_mem_open_notMem_iUnion_of_isMeagre {U : Set ℝ} (hUo : IsOpen U)
    (hUne : U.Nonempty) {ι : Type} (hι : #ι < Cardinal.covMeager)
    {A : ι → Set ℝ} (hA : ∀ i, IsMeagre (A i)) :
    ∃ x ∈ U, x ∉ ⋃ i, A i := by
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀
  let B : ℤ × ι → Set ℝ := fun p ↦ (Homeomorph.addRight ((p.1 : ℝ) * ε)) '' A p.2
  have hB_meagre : ∀ M ∈ Set.range B, IsMeagre M := by
    rintro _ ⟨⟨n, i⟩, rfl⟩
    exact (Homeomorph.addRight ((n : ℝ) * ε)).isInducing.isMeagre_image (hA i)
  have hB_card : #(Set.range B) < Cardinal.covMeager := by
    refine Cardinal.mk_range_le.trans_lt ?_
    rw [Cardinal.mk_prod, Cardinal.mk_int, Cardinal.lift_id, Cardinal.lift_id]
    rcases le_or_gt #ι Cardinal.aleph0.{0} with hle | hgt
    · calc
        Cardinal.aleph0.{0} * #ι ≤ Cardinal.aleph0.{0} * Cardinal.aleph0.{0} :=
          mul_le_mul_of_nonneg_left hle zero_le
        _ = Cardinal.aleph0.{0} := Cardinal.mul_eq_self le_rfl
        _ < Cardinal.covMeager := Cardinal.aleph0_lt_covMeager
    · rwa [Cardinal.aleph0_mul_eq hgt.le]
  obtain ⟨y, hy⟩ := Cardinal.exists_notMem_sUnion_of_card_lt_covMeager hB_card hB_meagre
  let k : ℤ := ⌊(y - x₀) / ε⌋
  refine ⟨y - (k : ℝ) * ε, hball ?_, ?_⟩
  · have hlo : (k : ℝ) * ε ≤ y - x₀ := (le_div_iff₀ hεpos).mp (Int.floor_le ((y - x₀) / ε))
    have hhi : y - x₀ < ((k : ℝ) + 1) * ε :=
      (div_lt_iff₀ hεpos).mp (Int.lt_floor_add_one ((y - x₀) / ε))
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [mem_iUnion, not_exists]
    intro i hmem
    apply hy
    refine mem_sUnion.mpr ⟨B (k, i), mem_range_self (k, i), y - (k : ℝ) * ε, hmem, ?_⟩
    change (y - (k : ℝ) * ε) + (k : ℝ) * ε = y
    ring

end MeagerAvoidance

/-! ### Transfinite construction of the generalized Luzin set -/

section GeneralizedLuzinSet

private lemma card_Iio_ordToType_lt {κ : Cardinal.{0}} (t : κ.ord.ToType) :
    #(Set.Iio t) < κ := by
  let eΘ : κ.ord.ToType ≃o Set.Iio κ.ord := Ordinal.ToType.mk.symm
  let e : Set.Iio t ≃ Set.Iio (eΘ t).1 :=
    { toFun := fun s ↦ ⟨(eΘ s.1).1, Set.mem_Iio.mpr (eΘ.lt_iff_lt.mpr s.2)⟩
      invFun := fun x ↦ ⟨eΘ.symm ⟨x.1, Set.mem_Iio.mpr
        (lt_trans (Set.mem_Iio.mp x.2) (Set.mem_Iio.mp (eΘ t).2))⟩,
        eΘ.lt_iff_lt.mp (by rw [eΘ.apply_symm_apply]; exact Set.mem_Iio.mp x.2)⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  have h : Cardinal.lift.{1, 0} #(Set.Iio t) = #(Set.Iio (eΘ t).1) := by
    simpa using Cardinal.lift_mk_eq.{0, 1, 0}.mpr ⟨e⟩
  rw [Ordinal.cardinalMk_Iio] at h
  have hcard : #(Set.Iio t) = (eΘ t).1.card := Cardinal.lift_inj.mp h
  rw [hcard]
  exact ((Ordinal.isInitial_ord κ).card_lt_card.mpr (Set.mem_Iio.mp (eΘ t).2)).trans_eq
    (Cardinal.card_ord κ)

private lemma card_Iio_alephTwo_le_alephOne (t : (Cardinal.aleph.{0} 2).ord.ToType) :
    #(Set.Iio t) ≤ Cardinal.aleph.{0} 1 := by
  have hlt : #(Set.Iio t) < Order.succ (Cardinal.aleph.{0} 1) := by
    rw [Cardinal.succ_aleph, one_add_one_eq_two]
    exact card_Iio_ordToType_lt t
  exact Order.lt_succ_iff.mp hlt

private lemma card_Iic_alephTwo_le_alephOne (t : (Cardinal.aleph.{0} 2).ord.ToType) :
    #(Set.Iic t) ≤ Cardinal.aleph.{0} 1 := by
  let e : Set.Iic t ≃ Option (Set.Iio t) :=
    { toFun := fun s ↦ if h : s.1 < t then some ⟨s.1, h⟩ else none
      invFun := fun o ↦ match o with
        | some s => ⟨s.1, Set.mem_Iic.mpr (le_of_lt s.2)⟩
        | none => ⟨t, Set.mem_Iic.mpr le_rfl⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        dsimp
        split_ifs with h
        · rfl
        · exact Subtype.ext (le_antisymm hs (not_lt.mp h)).symm
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some s => simp [Set.mem_Iio.mp s.2] }
  calc
    #(Set.Iic t) = #(Option (Set.Iio t)) := Cardinal.mk_congr e
    _ = #(Set.Iio t) + 1 := by simp
    _ ≤ Cardinal.aleph.{0} 1 + 1 := add_le_add (card_Iio_alephTwo_le_alephOne t) le_rfl
    _ ≤ Cardinal.aleph.{0} 1 + Cardinal.aleph.{0} 1 :=
      add_le_add le_rfl (Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_aleph 1))
    _ = Cardinal.aleph.{0} 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)

private lemma exists_surjective_of_card_le {A B : Type} [Nonempty A] (h : #A ≤ #B) :
    ∃ f : B → A, Function.Surjective f := by
  obtain ⟨e⟩ := (Cardinal.le_def A B).mp h
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

private lemma exists_surjective_of_lift_card_le {A : Type} {B : Type 1} [Nonempty A]
    (h : Cardinal.lift.{1, 0} #A ≤ #B) :
    ∃ f : B → A, Function.Surjective f := by
  obtain ⟨e⟩ := (@Cardinal.lift_mk_le.{0, 0, 1} A B).mp (by simpa using h)
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

/-- Under $\mathrm{MA}(\aleph_1)$ and $\mathfrak{c} = \aleph_2$, there exists a generalized Luzin
set $L \subseteq \mathbb{R}$ of cardinality $\aleph_2$ disjoint from $\mathbb{Q}$, meeting
every nonempty rational open interval $(p, q)$ ($p < q \in \mathbb{Q}$), hence dense in
$\mathbb{R}$, and intersecting every closed nowhere dense subset of $\mathbb{R}$ (and hence every
compact subset of $L$) in at most $\aleph_1$ points. -/
theorem exists_generalizedLuzinSet_of_martinsAxiom
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph.{0} 1))
    (hc : Cardinal.continuum.{0} = Cardinal.aleph.{0} 2) :
    ∃ L : Set ℝ,
      #L = Cardinal.aleph.{0} 2 ∧
      L ∩ Set.range ((↑) : ℚ → ℝ) = ∅ ∧
      (∀ p q : ℚ, p < q → ∃ r ∈ L, r ∈ Set.Ioo (p : ℝ) (q : ℝ)) ∧
      Dense L ∧
      (∀ F : Set ℝ, IsClosed F → IsNowhereDense F → #(L ∩ F : Set ℝ) ≤ Cardinal.aleph.{0} 1) ∧
      (∀ K : Set L, IsCompact K → #K ≤ Cardinal.aleph.{0} 1) := by
  classical
  let Θ := (Cardinal.aleph.{0} 2).ord.ToType
  let RatIoo := {pq : ℚ × ℚ // pq.1 < pq.2}
  let ClosedND := {F : Set ℝ // IsClosed F ∧ IsNowhereDense F}
  have hΘcard : #Θ = Cardinal.aleph.{0} 2 := Cardinal.mk_ord_toType _
  have hRatIoo_ne : Nonempty RatIoo := ⟨⟨(0, 1), by norm_num⟩⟩
  have hRatIoo_le : #RatIoo ≤ #Θ := by
    rw [hΘcard]
    exact (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans
      (Cardinal.aleph0_le_aleph 2)
  obtain ⟨I_enum, hI_surj⟩ := exists_surjective_of_card_le hRatIoo_le
  have hClosedND_ne : Nonempty ClosedND := ⟨⟨∅, isClosed_empty, isNowhereDense_empty⟩⟩
  have hClosedND_le : #ClosedND ≤ #Θ :=
    (card_closedNowhereDense_real_le_alephTwo hc).trans_eq hΘcard.symm
  obtain ⟨F_enum, hF_surj⟩ := exists_surjective_of_card_le hClosedND_le
  have hcov_gt : Cardinal.aleph.{0} 1 < Cardinal.covMeager :=
    Cardinal.MartinsAxiom.lt_covMeager hMA
  have hex_step : ∀ (t : Θ) (prev : ∀ s < t, ℝ),
      ∃ x ∈ Set.Ioo ((I_enum t).1.1 : ℝ) ((I_enum t).1.2 : ℝ),
        x ∉ Set.range ((↑) : ℚ → ℝ) ∧
        (∀ s (hs : s < t), x ≠ prev s hs) ∧
        (∀ s ≤ t, x ∉ (F_enum s).1) := by
    intro t prev
    let ι : Type := PUnit ⊕ Set.Iio t ⊕ Set.Iic t
    let A : ι → Set ℝ := fun i ↦ match i with
      | Sum.inl _ => Set.range ((↑) : ℚ → ℝ)
      | Sum.inr (Sum.inl s) => {prev s.1 s.2}
      | Sum.inr (Sum.inr s) => (F_enum s.1).1
    have hι_card : #ι < Cardinal.covMeager := by
      have hle : #ι ≤ Cardinal.aleph.{0} 1 := by
        simp only [ι, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.mk_punit]
        calc
          1 + (#(Set.Iio t) + #(Set.Iic t))
              ≤ 1 + (Cardinal.aleph.{0} 1 + Cardinal.aleph.{0} 1) :=
            add_le_add le_rfl (add_le_add (card_Iio_alephTwo_le_alephOne t)
              (card_Iic_alephTwo_le_alephOne t))
          _ = 1 + Cardinal.aleph.{0} 1 := by
            rw [Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)]
          _ ≤ Cardinal.aleph.{0} 1 + Cardinal.aleph.{0} 1 :=
            add_le_add (Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_aleph 1)) le_rfl
          _ = Cardinal.aleph.{0} 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
      exact hle.trans_lt hcov_gt
    have hA_meagre : ∀ i, IsMeagre (A i) := by
      rintro (⟨⟩ | ⟨s, hs⟩ | ⟨s, hs⟩)
      · exact (Set.countable_range ((↑) : ℚ → ℝ)).isMeagre
      · exact (Set.countable_singleton _).isMeagre
      · exact (F_enum s).2.2.isMeagre
    have hU_ne : (Set.Ioo ((I_enum t).1.1 : ℝ) ((I_enum t).1.2 : ℝ)).Nonempty :=
      ⟨(((I_enum t).1.1 : ℝ) + ((I_enum t).1.2 : ℝ)) / 2, by
        have hpq : ((I_enum t).1.1 : ℝ) < ((I_enum t).1.2 : ℝ) := Rat.cast_lt.mpr (I_enum t).2
        constructor <;> linarith⟩
    obtain ⟨x, hxU, hxA⟩ :=
      exists_mem_open_notMem_iUnion_of_isMeagre isOpen_Ioo hU_ne hι_card hA_meagre
    rw [mem_iUnion, not_exists] at hxA
    refine ⟨x, hxU, hxA (Sum.inl PUnit.unit), fun s hs heq ↦ ?_, fun s hs hmem ↦ ?_⟩
    · exact hxA (Sum.inr (Sum.inl ⟨s, hs⟩)) (by simp [A, heq])
    · exact hxA (Sum.inr (Sum.inr ⟨s, hs⟩)) hmem
  let step : ∀ (t : Θ), (∀ s < t, ℝ) → ℝ := fun t prev ↦ (hex_step t prev).choose
  let x : Θ → ℝ := WellFounded.fix wellFounded_lt step
  have hx_spec : ∀ t : Θ,
      x t ∈ Set.Ioo ((I_enum t).1.1 : ℝ) ((I_enum t).1.2 : ℝ) ∧
      x t ∉ Set.range ((↑) : ℚ → ℝ) ∧
      (∀ s (hs : s < t), x t ≠ x s) ∧
      (∀ s ≤ t, x t ∉ (F_enum s).1) := fun t ↦ by
    have hx_eq : x t = (hex_step t (fun s _ ↦ x s)).choose :=
      WellFounded.fix_eq wellFounded_lt step t
    have h := (hex_step t (fun s _ ↦ x s)).choose_spec
    simp only [← hx_eq] at h
    exact h
  let L : Set ℝ := Set.range x
  have hx_inj : Function.Injective x := by
    intro s t hst
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact absurd hst.symm ((hx_spec t).2.2.1 s hlt)
    · rfl
    · exact absurd hst ((hx_spec s).2.2.1 t hgt)
  have hL_card : #L = Cardinal.aleph.{0} 2 := by rw [Cardinal.mk_range_eq x hx_inj, hΘcard]
  have hL_rat : L ∩ Set.range ((↑) : ℚ → ℝ) = ∅ := by
    ext r; simp only [L, mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨t, rfl⟩; exact (hx_spec t).2.1
  have hL_ioo : ∀ p q : ℚ, p < q → ∃ r ∈ L, r ∈ Set.Ioo (p : ℝ) (q : ℝ) := by
    intro p q hpq; obtain ⟨t, ht⟩ := hI_surj ⟨(p, q), hpq⟩
    exact ⟨x t, mem_range_self t, by simpa [ht] using (hx_spec t).1⟩
  have hL_dense : Dense L := dense_iff_inter_open.mpr fun U hUo ⟨z, hzU⟩ ↦ by
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hUo z hzU
    obtain ⟨p, hzp, hp⟩ := exists_rat_btwn (sub_lt_self z hεpos)
    obtain ⟨q, hq, hzq⟩ := exists_rat_btwn (lt_add_of_pos_right z hεpos)
    obtain ⟨r, hrL, hrIoo⟩ := hL_ioo p q (Rat.cast_lt.mp (hp.trans hq))
    exact ⟨r, hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
      linarith [hrIoo.1, hrIoo.2]), hrL⟩
  have hL_nd : ∀ F : Set ℝ, IsClosed F → IsNowhereDense F →
      #(L ∩ F : Set ℝ) ≤ Cardinal.aleph.{0} 1 := by
    intro F hFcl hFnd; obtain ⟨s₀, hs₀⟩ := hF_surj ⟨F, hFcl, hFnd⟩
    have hsub : L ∩ F ⊆ x '' Set.Iio s₀ := by
      rintro r ⟨⟨t, rfl⟩, hrF⟩; refine ⟨t, ?_, rfl⟩; by_contra hnot
      have hnotmem := (hx_spec t).2.2.2 s₀ (not_lt.mp hnot)
      rw [hs₀] at hnotmem; exact hnotmem hrF
    exact (Cardinal.mk_le_mk_of_subset hsub).trans
      (Cardinal.mk_image_le.trans (card_Iio_alephTwo_le_alephOne s₀))
  have hL_comp : ∀ K : Set L, IsCompact K → #K ≤ Cardinal.aleph.{0} 1 := by
    intro K hK; let K_real : Set ℝ := ((↑) : L → ℝ) '' K
    have hK_cl : IsClosed K_real := (hK.image continuous_subtype_val).isClosed
    have hK_sub_L : K_real ⊆ L := Subtype.coe_image_subset L K
    have hK_compl_dense : Dense K_realᶜ := Rat.denseRange_cast.mono fun r hr hmem ↦ by
      have hmem_empty : r ∈ L ∩ Set.range ((↑) : ℚ → ℝ) := ⟨hK_sub_L hmem, hr⟩
      rwa [hL_rat] at hmem_empty
    have hK_nd : IsNowhereDense K_real :=
      (isClosed_isNowhereDense_iff_compl.mpr ⟨hK_cl.isOpen_compl, hK_compl_dense⟩).2
    have hcard_inter := hL_nd K_real hK_cl hK_nd
    rw [inter_eq_right.mpr hK_sub_L] at hcard_inter
    exact (Cardinal.mk_image_eq Subtype.val_injective).symm.trans_le hcard_inter
  exact ⟨L, hL_card, hL_rat, hL_ioo, hL_dense, hL_nd, hL_comp⟩

end GeneralizedLuzinSet

/-! ### The space $X = L \oplus \omega_1$ and consistency refutations -/

section CounterexampleSpace

private lemma regularSpace_sum_inl {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [RegularSpace A] {s : Set (A ⊕ B)} {a : A} (hs : IsClosed s) (ha : Sum.inl a ∉ s) :
    Disjoint (𝓝ˢ s) (𝓝 (Sum.inl a)) := by
  obtain ⟨U, hU, V, hV, hUV⟩ :=
    Filter.disjoint_iff.mp (RegularSpace.regular (hs.preimage continuous_inl) ha)
  obtain ⟨U₀, hU₀_open, hU₀_mem, hU₀_sub⟩ := mem_nhdsSet_iff_exists.mp hU
  obtain ⟨V₀, hV₀_sub, hV₀_open, haV₀⟩ := mem_nhds_iff.mp hV
  have hW₁ : IsOpen (Sum.inl '' U₀ ∪ Set.range (Sum.inr : B → A ⊕ B)) := by
    rw [isOpen_sum_iff]
    refine ⟨?_, ?_⟩ <;> [convert hU₀_open; convert isOpen_univ] <;>
      ext y <;> simp [Sum.inl_injective.eq_iff]
  have hW₂ : IsOpen (Sum.inl '' V₀ : Set (A ⊕ B)) := by
    rw [isOpen_sum_iff]
    refine ⟨?_, ?_⟩ <;> [convert hV₀_open; convert isOpen_empty] <;>
      ext y <;> simp [Sum.inl_injective.eq_iff]
  refine Filter.disjoint_iff.mpr
    ⟨Sum.inl '' U₀ ∪ Set.range (Sum.inr : B → A ⊕ B), hW₁.mem_nhdsSet.mpr ?_,
      Sum.inl '' V₀, hW₂.mem_nhds ⟨a, haV₀, rfl⟩, ?_⟩
  · rintro (a' | b') hy; exacts [Or.inl ⟨a', hU₀_mem hy, rfl⟩, Or.inr ⟨b', rfl⟩]
  · rw [Set.disjoint_left]
    rintro _ (⟨a₁, ha₁, rfl⟩ | ⟨b₁, rfl⟩) ⟨a₂, ha₂, heq⟩
    · exact Set.disjoint_left.mp hUV (hU₀_sub ha₁) (hV₀_sub (Sum.inl_injective heq.symm ▸ ha₂))
    · exact Sum.inl_ne_inr heq

private lemma regularSpace_sum {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [RegularSpace A] [RegularSpace B] : RegularSpace (A ⊕ B) := by
  refine ⟨fun {s x} hs hx ↦ ?_⟩
  rcases x with a | b
  · exact regularSpace_sum_inl hs hx
  · let e : B ⊕ A ≃ₜ A ⊕ B := Homeomorph.sumComm B A
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.disjoint_iff.mp
      (regularSpace_sum_inl (hs.preimage e.continuous) (by simpa [e] using hx))
    obtain ⟨U₀, hU₀_open, hU₀_mem, hU₀_sub⟩ := mem_nhdsSet_iff_exists.mp hU
    obtain ⟨V₀, hV₀_sub, hV₀_open, hbV₀⟩ := mem_nhds_iff.mp hV
    refine Filter.disjoint_iff.mpr ⟨e '' U₀, (e.isOpenMap U₀ hU₀_open).mem_nhdsSet.mpr ?_,
      e '' V₀, (e.isOpenMap V₀ hV₀_open).mem_nhds ⟨Sum.inl b, hbV₀, rfl⟩,
      (Set.disjoint_image_iff e.injective).mpr (hUV.mono hU₀_sub hV₀_sub)⟩
    exact fun x hx' ↦ ⟨e.symm x, hU₀_mem (by simpa [e] using hx'), e.apply_symm_apply x⟩

private lemma topologicalWeight_luzinSum (L : Set ℝ)
    {D : Type} [TopologicalSpace D] [DiscreteTopology D] (hD : #D = Cardinal.aleph.{0} 1) :
    topologicalWeight (↥L ⊕ D) = Cardinal.aleph.{0} 1 := by
  obtain ⟨ℬ_L, hℬ_L_cnt, -, hℬ_L⟩ := TopologicalSpace.exists_countable_basis ↥L
  let ℬ_D : Set (Set D) := {s | ∃ d : D, s = {d}}
  have hℬ_D_card : #ℬ_D ≤ #D := by
    rw [show ℬ_D = Set.range (fun d : D ↦ ({d} : Set D)) by ext s; simp [ℬ_D, eq_comm]]
    exact Cardinal.mk_range_le
  let ℬ : Set (Set (↥L ⊕ D)) := (fun u ↦ Sum.inl '' u) '' ℬ_L ∪ (fun u ↦ Sum.inr '' u) '' ℬ_D
  have hle : topologicalWeight (↥L ⊕ D) ≤ Cardinal.aleph.{0} 1 := by
    refine (topologicalWeight_le_card_of_isTopologicalBasis
      (hℬ_L.sum (isTopologicalBasis_singletons D))).trans ?_
    calc
      #ℬ ≤ #((fun u ↦ Sum.inl '' u) '' ℬ_L) + #((fun u ↦ Sum.inr '' u) '' ℬ_D) :=
        Cardinal.mk_union_le _ _
      _ ≤ #ℬ_L + #ℬ_D := add_le_add Cardinal.mk_image_le Cardinal.mk_image_le
      _ ≤ Cardinal.aleph0.{0} + #D :=
        add_le_add (Cardinal.mk_le_aleph0_iff.mpr hℬ_L_cnt.to_subtype) hℬ_D_card
      _ ≤ Cardinal.aleph.{0} 1 + Cardinal.aleph.{0} 1 := by
        rw [hD]; exact add_le_add (Cardinal.aleph0_le_aleph 1) le_rfl
      _ = Cardinal.aleph.{0} 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
  have hge : Cardinal.aleph.{0} 1 ≤ topologicalWeight (↥L ⊕ D) := by
    rw [topologicalWeight_def]
    refine le_csInf (nonempty_topologicalWeight_set _) ?_
    rintro _ ⟨ℬ', hℬ', rfl⟩
    have hsingle : ∀ d : D, ({Sum.inr d} : Set (↥L ⊕ D)) ∈ ℬ' := fun d ↦ by
      have hopen : IsOpen ({Sum.inr d} : Set (↥L ⊕ D)) := by
        rw [isOpen_sum_iff]
        have h1 : Sum.inl ⁻¹' ({Sum.inr d} : Set (↥L ⊕ D)) = ∅ := by ext y; simp
        rw [h1]; exact ⟨isOpen_empty, isOpen_discrete _⟩
      obtain ⟨B, hBℬ', hmem, hsub⟩ :=
        hℬ'.exists_subset_of_mem_open (mem_singleton (Sum.inr d)) hopen
      rwa [← Subset.antisymm hsub (singleton_subset_iff.mpr hmem)]
    refine hD ▸ Cardinal.mk_le_of_injective (f := fun d : D ↦ (⟨{Sum.inr d}, hsingle d⟩ : ↥ℬ'))
      fun d₁ d₂ heq ↦ Sum.inr_injective (singleton_injective (congrArg Subtype.val heq))
  exact le_antisymm hle hge

private lemma card_Ico_omega0_omega1 :
    #(Set.Ico Ordinal.omega0.{0} (Ordinal.omega.{0} 1)) =
      Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
  have hIio1 : #(Set.Iio (Ordinal.omega.{0} 1)) = Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
    rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega]
  have hIio0 : #(Set.Iio Ordinal.omega0.{0}) = Cardinal.lift.{1, 0} Cardinal.aleph0.{0} := by
    rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega0]
  have hle : #(Set.Ico Ordinal.omega0.{0} (Ordinal.omega.{0} 1)) ≤
      Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
    rw [← hIio1]
    exact Cardinal.mk_le_mk_of_subset fun _ h ↦ h.2
  have hge : Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) ≤
      #(Set.Ico Ordinal.omega0.{0} (Ordinal.omega.{0} 1)) := by
    by_contra! hlt
    have hsucc : Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) =
        Order.succ (Cardinal.lift.{1, 0} Cardinal.aleph0.{0}) := by
      rw [Cardinal.lift_aleph, Ordinal.lift_one, Cardinal.lift_aleph0, ← Cardinal.aleph_zero,
        Cardinal.succ_aleph, zero_add]
    have hlt' : #(Set.Ico Ordinal.omega0.{0} (Ordinal.omega.{0} 1)) ≤
        Cardinal.lift.{1, 0} Cardinal.aleph0.{0} := Order.lt_succ_iff.mp (hsucc ▸ hlt)
    have hsub : Set.Iio (Ordinal.omega.{0} 1) ⊆
        Set.Iio Ordinal.omega0.{0} ∪ Set.Ico Ordinal.omega0.{0} (Ordinal.omega.{0} 1) := by
      intro x hx
      rcases lt_or_ge x Ordinal.omega0.{0} with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
    have hle1 : Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) ≤
        Cardinal.lift.{1, 0} Cardinal.aleph0.{0} := by
      calc
        Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) = #(Set.Iio (Ordinal.omega.{0} 1)) :=
          hIio1.symm
        _ ≤ #(Set.Iio Ordinal.omega0.{0} ∪
              Set.Ico Ordinal.omega0.{0} (Ordinal.omega.{0} 1) : Set Ordinal.{0}) :=
          Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #(Set.Iio Ordinal.omega0.{0}) +
              #(Set.Ico Ordinal.omega0.{0} (Ordinal.omega.{0} 1)) := Cardinal.mk_union_le _ _
        _ ≤ Cardinal.lift.{1, 0} Cardinal.aleph0.{0} +
              Cardinal.lift.{1, 0} Cardinal.aleph0.{0} := add_le_add hIio0.le hlt'
        _ = Cardinal.lift.{1, 0} Cardinal.aleph0.{0} := by
          rw [← Cardinal.lift_add, Cardinal.add_eq_self le_rfl]
    exact not_lt_of_ge (Cardinal.lift_le.mp hle1) (Cardinal.aleph0_lt_aleph.mpr zero_lt_one)
  exact le_antisymm hle hge

private noncomputable def toNatOrd0 (β : Ordinal.{0}) : ℕ := by
  classical exact if h : β < Ordinal.omega0.{0} then (Ordinal.lt_omega0.mp h).choose else 0

private lemma natCast_toNatOrd0 {β : Ordinal.{0}} (hβ : β < Ordinal.omega0.{0}) :
    ((toNatOrd0 β : ℕ) : Ordinal.{0}) = β := by
  classical
  dsimp only [toNatOrd0]
  simp only [hβ, ↓reduceDIte]
  exact (Ordinal.lt_omega0.mp hβ).choose_spec.symm

private lemma toNatOrd0_natCast (n : ℕ) : toNatOrd0 (n : Ordinal.{0}) = n :=
  Nat.cast_injective (natCast_toNatOrd0 (Ordinal.natCast_lt_omega0 n))

private lemma bobWinningStrategyOrd_luzinSum
    {L : Set ℝ} (hL_ioo : ∀ p q : ℚ, p < q → ∃ r ∈ L, r ∈ Set.Ioo (p : ℝ) (q : ℝ))
    (hL_nd : ∀ F : Set ℝ, IsClosed F → IsNowhereDense F → #(L ∩ F : Set ℝ) ≤ Cardinal.aleph.{0} 1)
    {D : Type} [TopologicalSpace D] [DiscreteTopology D] (hD : #D = Cardinal.aleph.{0} 1) :
    HasBobWinningStrategyOrd (properOpenCovers (↥L ⊕ D)) (properOpenCovers (↥L ⊕ D))
      (topologicalWeight (↥L ⊕ D)).ord := by
  classical
  rw [topologicalWeight_luzinSum L hD, Cardinal.ord_aleph]
  let X := ↥L ⊕ D
  let RatIoo := {pq : ℚ × ℚ // pq.1 < pq.2}
  have hRatIoo_ne : Nonempty RatIoo := ⟨⟨(0, 1), by norm_num⟩⟩
  have hRatIoo_le : #RatIoo ≤ #ℕ := by
    rw [Cardinal.mk_nat]
    exact Cardinal.mk_le_aleph0_iff.mpr inferInstance
  obtain ⟨I_nat, hI_surj⟩ := exists_surjective_of_card_le hRatIoo_le
  have hy_ex : ∀ n : ℕ, ∃ y : ↥L,
      (y : ℝ) ∈ Set.Ioo ((I_nat n).1.1 : ℝ) ((I_nat n).1.2 : ℝ) := fun n ↦ by
    obtain ⟨r, hrL, hrIoo⟩ := hL_ioo (I_nat n).1.1 (I_nat n).1.2 (I_nat n).2
    exact ⟨⟨r, hrL⟩, hrIoo⟩
  let y : ℕ → ↥L := fun n ↦ (hy_ex n).choose
  have hy_mem : ∀ n : ℕ, (y n : ℝ) ∈ Set.Ioo ((I_nat n).1.1 : ℝ) ((I_nat n).1.2 : ℝ) :=
    fun n ↦ (hy_ex n).choose_spec
  let pickOpen : Set (Set X) → X → Finset (Set X) := fun 𝒰 z ↦
    if h : 𝒰 ∈ properOpenCovers X then
      {(mem_sUnion.mp ((isProperCover_iff.mp (mem_properOpenCovers_iff.mp h).2).1 ▸
        mem_univ z)).choose}
    else ∅
  have hpick_sub : ∀ {𝒰 : Set (Set X)} {z : X},
      𝒰 ∈ properOpenCovers X → (pickOpen 𝒰 z : Set (Set X)) ⊆ 𝒰 := by
    intro 𝒰 z h𝒰 W hW
    simp only [pickOpen, h𝒰, ↓reduceDIte, Finset.coe_singleton, mem_singleton_iff] at hW
    subst hW
    exact (mem_sUnion.mp ((isProperCover_iff.mp (mem_properOpenCovers_iff.mp h𝒰).2).1 ▸
      mem_univ z)).choose_spec.1
  have hpick_mem : ∀ {𝒰 : Set (Set X)} {z : X},
      𝒰 ∈ properOpenCovers X → z ∈ ⋃ W ∈ (pickOpen 𝒰 z : Set (Set X)), W := by
    intro 𝒰 z h𝒰
    simp only [pickOpen, h𝒰, ↓reduceDIte, Finset.coe_singleton, mem_iUnion, mem_singleton_iff,
      exists_prop, exists_eq_left]
    exact (mem_sUnion.mp ((isProperCover_iff.mp (mem_properOpenCovers_iff.mp h𝒰).2).1 ▸
      mem_univ z)).choose_spec.2
  let covered : (ℕ → Set (Set X)) → Set X :=
    fun U₀ ↦ ⋃ n : ℕ, ⋃ W ∈ (pickOpen (U₀ n) (Sum.inl (y n)) : Set (Set X)), W
  have hrem_card : ∀ U₀ : ℕ → Set (Set X), (∀ n, U₀ n ∈ properOpenCovers X) →
      Cardinal.lift.{1, 0} #((covered U₀)ᶜ : Set X) ≤
        #(Set.Ico Ordinal.omega0.{0} (Ordinal.omega.{0} 1)) := by
    intro U₀ hU₀
    have hV_ex : ∀ n : ℕ, ∃ V : Set ℝ, IsOpen V ∧
        ((↑) : ↥L → ℝ) ⁻¹' V =
          Sum.inl ⁻¹' (⋃ W ∈ (pickOpen (U₀ n) (Sum.inl (y n)) : Set (Set X)), W) := by
      intro n
      have hopenW : IsOpen (⋃ W ∈ (pickOpen (U₀ n) (Sum.inl (y n)) : Set (Set X)), W) :=
        isOpen_biUnion fun W hW ↦
          (mem_properOpenCovers_iff.mp (hU₀ n)).1 W (hpick_sub (hU₀ n) hW)
      exact isOpen_induced_iff.mp (hopenW.preimage continuous_inl)
    let V : ℕ → Set ℝ := fun n ↦ (hV_ex n).choose
    have hVo : ∀ n, IsOpen (V n) := fun n ↦ (hV_ex n).choose_spec.1
    have hVpre : ∀ n, ((↑) : ↥L → ℝ) ⁻¹' V n =
        Sum.inl ⁻¹' (⋃ W ∈ (pickOpen (U₀ n) (Sum.inl (y n)) : Set (Set X)), W) :=
      fun n ↦ (hV_ex n).choose_spec.2
    let G : Set ℝ := ⋃ n : ℕ, V n
    have hGo : IsOpen G := isOpen_iUnion hVo
    have hGd : Dense G := dense_iff_inter_open.mpr fun O hOo ⟨z, hzO⟩ ↦ by
      obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hOo z hzO
      obtain ⟨p, hzp, hp⟩ := exists_rat_btwn (sub_lt_self z hεpos)
      obtain ⟨q, hq, hzq⟩ := exists_rat_btwn (lt_add_of_pos_right z hεpos)
      obtain ⟨n, hn⟩ := hI_surj ⟨(p, q), Rat.cast_lt.mp (hp.trans hq)⟩
      have hyn_mem : (y n : ℝ) ∈ Set.Ioo (p : ℝ) (q : ℝ) := by simpa [hn] using hy_mem n
      have hynV : (y n : ℝ) ∈ V n := by
        have hcov := hpick_mem (hU₀ n) (z := Sum.inl (y n))
        change y n ∈ Sum.inl ⁻¹' (⋃ W ∈ (pickOpen (U₀ n) (Sum.inl (y n)) : Set (Set X)), W)
          at hcov
        rwa [← hVpre n] at hcov
      exact ⟨(y n : ℝ), hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
        linarith [hyn_mem.1, hyn_mem.2, hzp, hzq]), mem_iUnion.mpr ⟨n, hynV⟩⟩
    have hGc : IsClosed Gᶜ ∧ IsNowhereDense Gᶜ := by
      rw [isClosed_isNowhereDense_iff_compl, compl_compl]; exact ⟨hGo, hGd⟩
    have hLGc := hL_nd Gᶜ hGc.1 hGc.2
    have hrem_sub : (covered U₀)ᶜ ⊆
        (Sum.inl '' (((↑) : ↥L → ℝ) ⁻¹' (L ∩ Gᶜ))) ∪ Set.range Sum.inr := by
      rintro (z | d) hz
      · refine Or.inl ⟨z, ⟨z.2, fun hzG ↦ hz ?_⟩, rfl⟩
        obtain ⟨n, hzn⟩ := mem_iUnion.mp hzG
        have hcov_n : z ∈ Sum.inl ⁻¹'
            (⋃ W ∈ (pickOpen (U₀ n) (Sum.inl (y n)) : Set (Set X)), W) := by
          rw [← hVpre n]; exact hzn
        exact mem_iUnion.mpr ⟨n, hcov_n⟩
      · exact Or.inr ⟨d, rfl⟩
    rw [card_Ico_omega0_omega1, Cardinal.lift_le]
    calc
      #((covered U₀)ᶜ : Set X)
          ≤ #((Sum.inl '' (((↑) : ↥L → ℝ) ⁻¹' (L ∩ Gᶜ))) ∪ Set.range Sum.inr : Set X) :=
        Cardinal.mk_le_mk_of_subset hrem_sub
      _ ≤ #(Sum.inl '' (((↑) : ↥L → ℝ) ⁻¹' (L ∩ Gᶜ))) + #(Set.range (Sum.inr : D → X)) :=
        Cardinal.mk_union_le _ _
      _ ≤ #(((↑) : ↥L → ℝ) ⁻¹' (L ∩ Gᶜ)) + #D :=
        add_le_add Cardinal.mk_image_le Cardinal.mk_range_le
      _ ≤ #(L ∩ Gᶜ : Set ℝ) + #D := by
        refine add_le_add (Cardinal.mk_le_of_injective (f := fun z : ((↑) : ↥L → ℝ) ⁻¹' (L ∩ Gᶜ) ↦
          (⟨(z.1 : ℝ), z.2⟩ : ↥(L ∩ Gᶜ))) fun z₁ z₂ heq ↦ ?_) le_rfl
        exact Subtype.ext (Subtype.ext (Subtype.mk.inj heq))
      _ ≤ Cardinal.aleph.{0} 1 + Cardinal.aleph.{0} 1 := add_le_add hLGc hD.le
      _ = Cardinal.aleph.{0} 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
  let x₀_arb : X := Sum.inl (y 0)
  let tailMap : (ℕ → Set (Set X)) → Set.Ico Ordinal.omega0.{0} (Ordinal.omega.{0} 1) → X :=
    fun U₀ ↦ if h : Cardinal.lift.{1, 0} #((covered U₀)ᶜ : Set X) ≤
        #(Set.Ico Ordinal.omega0.{0} (Ordinal.omega.{0} 1)) then
      if hne : ((covered U₀)ᶜ : Set X).Nonempty then
        let _ : Nonempty ↥((covered U₀)ᶜ) := ⟨⟨hne.some, hne.some_mem⟩⟩
        fun α ↦ ((exists_surjective_of_lift_card_le h).choose α).1
      else fun _ ↦ x₀_arb
    else fun _ ↦ x₀_arb
  have htail_cov : ∀ (U₀ : ℕ → Set (Set X)), (∀ n, U₀ n ∈ properOpenCovers X) →
      ∀ x : X, x ∉ covered U₀ → ∃ α, tailMap U₀ α = x := by
    intro U₀ hU₀ x hx
    have hcard := hrem_card U₀ hU₀
    have hne : ((covered U₀)ᶜ : Set X).Nonempty := ⟨x, hx⟩
    dsimp only [tailMap]
    simp only [hcard, ↓reduceDIte, hne]
    let _ : Nonempty ↥((covered U₀)ᶜ) := ⟨⟨hne.some, hne.some_mem⟩⟩
    obtain ⟨α, hα⟩ := (exists_surjective_of_lift_card_le hcard).choose_spec ⟨x, hx⟩
    exact ⟨α, congrArg Subtype.val hα⟩
  have hωlt : Ordinal.omega0.{0} < Ordinal.omega.{0} 1 := by
    rw [← Ordinal.omega_zero]
    exact Ordinal.omega_lt_omega.mpr zero_lt_one
  let σ : FinSelectionStrategyOrd X (Ordinal.omega.{0} 1) := fun β hβ u ↦
    if hω : β < Ordinal.omega0.{0} then
      pickOpen (u β le_rfl) (Sum.inl (y (toNatOrd0 β)))
    else
      let U₀ : ℕ → Set (Set X) := fun n ↦
        u (n : Ordinal.{0}) (le_of_lt (lt_of_lt_of_le (Ordinal.natCast_lt_omega0 n)
          (not_lt.mp hω)))
      pickOpen (u β le_rfl) (tailMap U₀ ⟨β, not_lt.mp hω, hβ⟩)
  refine hasBobWinningStrategyOrd_iff.mpr
    ⟨σ, isLegalFinSelectionStrategyOrd_iff.mpr fun β hβ u hu ↦ ?_, fun U hU ↦ ?_⟩
  · dsimp only [σ]
    split_ifs with hω
    · exact hpick_sub (hu β le_rfl)
    · exact hpick_sub (hu β le_rfl)
  · refine mem_properOpenCovers_iff.mpr ⟨?_, isProperCover_iff.mpr ⟨?_, ?_⟩⟩
    · intro W hW
      obtain ⟨β, hW₁⟩ := mem_iUnion.mp hW
      obtain ⟨hβ, hW₂⟩ := mem_iUnion.mp hW₁
      have hsub : (σ β hβ (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ hβ)) : Set (Set X)) ⊆ U β hβ := by
        dsimp only [σ]; split_ifs
        · exact hpick_sub (hU β hβ)
        · exact hpick_sub (hU β hβ)
      exact (mem_properOpenCovers_iff.mp (hU β hβ)).1 W (hsub hW₂)
    · refine eq_univ_iff_forall.mpr fun x ↦ ?_
      let U₀ : ℕ → Set (Set X) :=
        fun n ↦ U (n : Ordinal.{0}) (lt_trans (Ordinal.natCast_lt_omega0 n) hωlt)
      have hU₀ : ∀ n, U₀ n ∈ properOpenCovers X := fun n ↦ hU _ _
      by_cases hx : x ∈ covered U₀
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp hn
        refine mem_sUnion.mpr ⟨W, mem_iUnion.mpr ⟨(n : Ordinal.{0}),
          mem_iUnion.mpr ⟨lt_trans (Ordinal.natCast_lt_omega0 n) hωlt, ?_⟩⟩, hxW⟩
        dsimp only [σ]
        simp only [Ordinal.natCast_lt_omega0 n, ↓reduceDIte, toNatOrd0_natCast]
        exact hW
      · obtain ⟨⟨β, hωβ, hβ⟩, htail⟩ := htail_cov U₀ hU₀ x hx
        have hmem := hpick_mem (hU β hβ) (z := x)
        obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp hmem
        refine mem_sUnion.mpr ⟨W, mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβ, ?_⟩⟩, hxW⟩
        dsimp only [σ]
        simp only [not_lt.mpr hωβ, ↓reduceDIte]
        have hU₀_eq : (fun n : ℕ ↦ U (n : Ordinal.{0})
            (lt_of_le_of_lt (le_of_lt (lt_of_lt_of_le (Ordinal.natCast_lt_omega0 n) hωβ)) hβ)) =
            U₀ := rfl
        rw [hU₀_eq, htail]
        exact hW
    · intro huniv
      obtain ⟨β, hW₁⟩ := mem_iUnion.mp huniv
      obtain ⟨hβ, hW₂⟩ := mem_iUnion.mp hW₁
      have hsub : (σ β hβ (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ hβ)) : Set (Set X)) ⊆ U β hβ := by
        dsimp only [σ]; split_ifs
        · exact hpick_sub (hU β hβ)
        · exact hpick_sub (hU β hβ)
      exact (isProperCover_iff.mp (mem_properOpenCovers_iff.mp (hU β hβ)).2).2 (hsub hW₂)

private lemma isCompact_closure_of_isRelativelyAlmostCompact {X : Type*} [TopologicalSpace X]
    [RegularSpace X] {K : Set X} (hK : IsRelativelyAlmostCompact K) :
    IsCompact (closure K) := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hU_open hU_cov ↦ ?_
  let 𝒱 : Set (Set X) :=
    {W : Set X | IsOpen W ∧ ((∃ i : ι, closure W ⊆ U i) ∨ Disjoint (closure W) (closure K))}
  have h𝒱_open : ∀ W ∈ 𝒱, IsOpen W := fun _ hW ↦ hW.1
  have h𝒱_cov : ⋃₀ 𝒱 = Set.univ := eq_univ_iff_forall.mpr fun x ↦ by
    by_cases hx : x ∈ closure K
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hU_cov hx)
      obtain ⟨W, hWo, hxW, hWsub⟩ := isCompact_singleton.exists_isOpen_closure_subset
        ((hU_open i).mem_nhdsSet.mpr (singleton_subset_iff.mpr hxi))
      exact mem_sUnion.mpr ⟨W, ⟨hWo, Or.inl ⟨i, hWsub⟩⟩, singleton_subset_iff.mp hxW⟩
    · obtain ⟨W, hWo, hxW, hWsub⟩ := isCompact_singleton.exists_isOpen_closure_subset
        (isClosed_closure.isOpen_compl.mem_nhdsSet.mpr (singleton_subset_iff.mpr hx))
      exact mem_sUnion.mpr ⟨W, ⟨hWo, Or.inr (subset_compl_iff_disjoint_right.mp hWsub)⟩,
        singleton_subset_iff.mp hxW⟩
  obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ := (isRelativelyAlmostCompact_iff.mp hK) 𝒱 h𝒱_open h𝒱_cov
  let ℱ' : Set (Set X) := {W ∈ ℱ | ∃ i : ι, closure W ⊆ U i}
  have hℱ'fin : ℱ'.Finite := hℱfin.subset fun _ hW ↦ hW.1
  have hK_sub : K ⊆ ⋃ W ∈ ℱ', closure W := fun x hxK ↦ by
    obtain ⟨W, hWℱ, hxWcl⟩ := mem_iUnion₂.mp (hℱcov hxK)
    rcases (hℱsub hWℱ).2 with hcov | hdisj
    · exact mem_iUnion₂.mpr ⟨W, ⟨hWℱ, hcov⟩, hxWcl⟩
    · exact (Set.disjoint_left.mp hdisj hxWcl (subset_closure hxK)).elim
  have hcl_sub : closure K ⊆ ⋃ W ∈ ℱ', closure W :=
    (hℱ'fin.isClosed_biUnion fun _ _ ↦ isClosed_closure).closure_subset_iff.mpr hK_sub
  choose idx hidx using fun W : ℱ' ↦ W.2.2
  refine ⟨hℱ'fin.toFinset.attach.image fun W ↦ idx ⟨W.1, hℱ'fin.mem_toFinset.mp W.2⟩,
    fun x hxcl ↦ ?_⟩
  obtain ⟨W, hWℱ', hxWcl⟩ := mem_iUnion₂.mp (hcl_sub hxcl)
  exact mem_iUnion₂.mpr ⟨idx ⟨W, hWℱ'⟩,
    Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨W, hℱ'fin.mem_toFinset.mpr hWℱ'⟩),
    hidx ⟨W, hWℱ'⟩ hxWcl⟩

/-- Combined consistency counterexample on $X = L \oplus \omega_1$ under
$\mathrm{MA}(\aleph_1) + (\mathfrak{c} = \aleph_2)$: $X$ is regular of topological weight
$\aleph_1$, Bob has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}^{w(X)}(\mathcal{O}(X), \mathcal{O}(X))$ (and hence in
$\mathsf{G}_{\mathrm{fin}}^{w(X)}(\mathcal{O}(X), \overline{\mathcal{O}}(X))$), yet $X$ is
neither a union of at most $w(X)$ compact sets nor a union of at most $w(X)$ relatively almost
compact sets. -/
theorem exists_regularSpace_weight_alephOne_bobWinningStrategyOrd_not_compact_union
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph.{0} 1))
    (hc : Cardinal.continuum.{0} = Cardinal.aleph.{0} 2) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : RegularSpace X),
      topologicalWeight X = Cardinal.aleph.{0} 1 ∧
      HasBobWinningStrategyOrd (properOpenCovers X) (properOpenCovers X)
        (topologicalWeight X).ord ∧
      HasBobWinningStrategyOrd (properOpenCovers X) (closureOpenCovers X)
        (topologicalWeight X).ord ∧
      (¬ ∃ (ι : Type) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
        (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ) ∧
      (¬ ∃ (ι : Type) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
        (∀ i, IsRelativelyAlmostCompact (K i)) ∧ ⋃ i, K i = Set.univ) := by
  obtain ⟨L, hL_card, _, hL_ioo, _, hL_nd, hL_comp⟩ :=
    exists_generalizedLuzinSet_of_martinsAxiom hMA hc
  let D := (Cardinal.aleph.{0} 1).ord.ToType
  let _ : TopologicalSpace D := ⊥
  have hD_disc : DiscreteTopology D := discreteTopology_bot D
  have hD_reg : RegularSpace D :=
    ⟨fun {s a} _ ha ↦ Filter.disjoint_iff.mpr
      ⟨s, (isOpen_discrete s).mem_nhdsSet.mpr Subset.rfl,
       {a}, (isOpen_discrete {a}).mem_nhds rfl, disjoint_singleton_right.mpr ha⟩⟩
  have hL_reg : RegularSpace ↥L :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing ((↑) : ↥L → ℝ)).regularSpace
  have hX_reg : RegularSpace (↥L ⊕ D) := regularSpace_sum
  have hD_card : #D = Cardinal.aleph.{0} 1 := Cardinal.mk_ord_toType _
  have hwt : topologicalWeight (↥L ⊕ D) = Cardinal.aleph.{0} 1 :=
    topologicalWeight_luzinSum L hD_card
  have hwin : HasBobWinningStrategyOrd (properOpenCovers (↥L ⊕ D))
      (properOpenCovers (↥L ⊕ D)) (topologicalWeight (↥L ⊕ D)).ord :=
    bobWinningStrategyOrd_luzinSum hL_ioo hL_nd hD_card
  have hwin_almost : HasBobWinningStrategyOrd (properOpenCovers (↥L ⊕ D))
      (closureOpenCovers (↥L ⊕ D)) (topologicalWeight (↥L ⊕ D)).ord := by
    refine hwin.mono Subset.rfl fun 𝒰 h𝒰 ↦ ?_
    obtain ⟨hopen, hprop⟩ := mem_properOpenCovers_iff.mp h𝒰
    refine mem_closureOpenCovers_iff.mpr (isClosureCover_iff.mpr ⟨hopen,
      eq_univ_iff_forall.mpr fun x ↦ ?_⟩)
    obtain ⟨U, hU𝒰, hxU⟩ := mem_sUnion.mp ((isProperCover_iff.mp hprop).1 ▸ mem_univ x)
    exact mem_iUnion₂.mpr ⟨U, hU𝒰, subset_closure hxU⟩
  have hno_comp : ¬ ∃ (ι : Type) (_ : #ι ≤ topologicalWeight (↥L ⊕ D))
      (K : ι → Set (↥L ⊕ D)), (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ := by
    rintro ⟨ι, hι, K, hK_comp, hK_cov⟩
    rw [hwt] at hι
    let K' : ι → Set ↥L := fun i ↦ Sum.inl ⁻¹' K i
    have hK'_comp : ∀ i, IsCompact (K' i) :=
      fun i ↦ Topology.IsClosedEmbedding.inl.isCompact_preimage (hK_comp i)
    have hK'_cov : ⋃ i, K' i = Set.univ := by
      ext y
      simp only [mem_iUnion, mem_preimage, K', mem_univ, iff_true]
      exact mem_iUnion.mp (hK_cov ▸ mem_univ (Sum.inl y))
    have hle_L : #↥L ≤ Cardinal.aleph.{0} 1 := by
      rw [← Cardinal.mk_univ, ← hK'_cov]
      refine (Cardinal.mk_iUnion_le _).trans ?_
      rcases isEmpty_or_nonempty ι with hι_empty | hι_ne
      · rw [Cardinal.mk_eq_zero ι, zero_mul]; exact zero_le
      · refine (mul_le_mul' hι (ciSup_le fun i ↦ hL_comp (K' i) (hK'_comp i))).trans_eq ?_
        exact Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)
    have hcard_L : #↥L = Cardinal.aleph.{0} 2 := by simpa using hL_card
    have hlt_L : Cardinal.aleph.{0} 1 < Cardinal.aleph.{0} 2 :=
      Cardinal.aleph_lt_aleph.mpr (by norm_num)
    exact not_lt_of_ge (hcard_L ▸ hle_L) hlt_L
  have hno_almost : ¬ ∃ (ι : Type) (_ : #ι ≤ topologicalWeight (↥L ⊕ D))
      (K : ι → Set (↥L ⊕ D)), (∀ i, IsRelativelyAlmostCompact (K i)) ∧ ⋃ i, K i = Set.univ := by
    rintro ⟨ι, hι, K, hK_almost, hK_cov⟩
    exact hno_comp ⟨ι, hι, fun i ↦ closure (K i),
      fun i ↦ isCompact_closure_of_isRelativelyAlmostCompact (hK_almost i),
      eq_univ_of_univ_subset (hK_cov ▸ iUnion_mono fun _ ↦ subset_closure)⟩
  exact ⟨↥L ⊕ D, inferInstance, hX_reg, hwt, hwin, hwin_almost, hno_comp, hno_almost⟩

/-- Refutation of Theorem 4.4 (`\label{thm:Mgame2}`, `23-01-30BookPfsII.tex:849-853`) without the
cardinal-power closure assumption $\forall \mu < w(X), w(X)^\mu \le w(X)$: under
$\mathrm{MA}(\aleph_1) + (\mathfrak{c} = \aleph_2)$, there exists a regular space $X$ in which
Bob has a winning strategy in $\mathsf{G}_{\mathrm{fin}}^{w(X)}(\mathcal{O}(X), \mathcal{O}(X))$,
yet $X$ is not a union of at most $w(X)$ compact subsets. -/
theorem not_forall_regularSpace_bobWinningStrategyOrd_compact_union_of_martinsAxiom :
    Cardinal.MartinsAxiom (Cardinal.aleph.{0} 1) →
      Cardinal.continuum.{0} = Cardinal.aleph.{0} 2 →
      ¬ ∀ (X : Type) [TopologicalSpace X] [RegularSpace X],
        HasBobWinningStrategyOrd (properOpenCovers X) (properOpenCovers X)
          (topologicalWeight X).ord →
        ∃ (ι : Type) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
          (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ := fun hMA hc hall ↦
  let ⟨X, _, _, _, hwin, _, hno_comp, _⟩ :=
    exists_regularSpace_weight_alephOne_bobWinningStrategyOrd_not_compact_union hMA hc
  hno_comp (hall X hwin)

/-- Refutation of the almost-Menger analogue of Theorem 4.4 (`23-01-30BookPfsII.tex:932`) without
the cardinal-power closure assumption $\forall \mu < w(X), w(X)^\mu \le w(X)$: under
$\mathrm{MA}(\aleph_1) + (\mathfrak{c} = \aleph_2)$, there exists a regular space $X$ in which
Bob has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}^{w(X)}(\mathcal{O}(X), \overline{\mathcal{O}}(X))$, yet $X$ is not
a union of at most $w(X)$ relatively almost compact subsets. -/
theorem not_forall_regularSpace_bobWinningStrategyOrd_closure_relAlmostCompact_of_martinsAxiom :
    Cardinal.MartinsAxiom (Cardinal.aleph.{0} 1) →
      Cardinal.continuum.{0} = Cardinal.aleph.{0} 2 →
      ¬ ∀ (X : Type) [TopologicalSpace X] [RegularSpace X],
        HasBobWinningStrategyOrd (properOpenCovers X) (closureOpenCovers X)
          (topologicalWeight X).ord →
        ∃ (ι : Type) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
          (∀ i, IsRelativelyAlmostCompact (K i)) ∧ ⋃ i, K i = Set.univ := fun hMA hc hall ↦
  let ⟨X, _, _, _, _, hwin_almost, _, hno_almost⟩ :=
    exists_regularSpace_weight_alephOne_bobWinningStrategyOrd_not_compact_union hMA hc
  hno_almost (hall X hwin_almost)

end CounterexampleSpace

end Papers.arxiv_2301_13158
