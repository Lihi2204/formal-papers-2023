module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Almost
   paratopological groups", arXiv:2306.06241, https://arxiv.org/abs/2306.06241. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.Metacompact
public import Papers.arxiv_2306_06241.Defs

import Mathlib.Data.Nat.Nth
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Separation.Regular

/-!
# $\omega$-Cellularity of Spaces with a Separately Continuous Mal'tsev Operation

This module formalizes Section 5 (`maltcev.tex`) of Evgenii Reznichenko, *Almost paratopological
groups* (`arXiv:2306.06241`):

- Property $\mathrm{(U_s)}$ (`HasPropertyUs`) for uncountable families of points and countable
  collections of closed sets indexed by $\omega_1$;
- `hasPropertyUs_of_countable_network`: every regular space admitting a countable network modulo a
  cover by closed countably compact sets satisfies $\mathrm{(U_s)}$ (without requiring $T_1$);
- Proposition `\ref{p:maltcev:cel:1}` (`IsSigmaSpace.hasPropertyUs`): every regular $T_1$
  $\Sigma$-space with countable extent (`HasCountableExtent`) satisfies
  $\mathrm{(U_s)}$;
- Proposition `\ref{p:maltcev:cel:2}`: every regular space with a separately continuous Mal'tsev
  operation satisfying $\mathrm{(U_s)}$ is $\omega$-cellular;
- Theorem `\ref{t:maltcev:cel:1}`: every regular $T_1$ $\Sigma$-space with countable extent
  admitting a separately continuous Mal'tsev operation is $\omega$-cellular;
- Corollary `\ref{c:maltcev:cel:1}`: every regular closely $\sigma$-countably compact or
  countably compact space admitting a separately continuous Mal'tsev operation is
  $\omega$-cellular (without requiring $T_1$).

## Main declarations

- `HasPropertyUs`, `hasPropertyUs_iff`: property $\mathrm{(U_s)}$ on topological spaces.
- `hasPropertyUs_of_countable_network`: $\mathrm{(U_s)}$ from a countable network modulo closed
  countably compact sets (for arbitrary regular spaces).
- `IsSigmaSpace.hasPropertyUs`: Proposition `\ref{p:maltcev:cel:1}`.
- `IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_hasPropertyUs`: Proposition
  `\ref{p:maltcev:cel:2}`.
- `IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_isSigmaSpace`:
  Theorem `\ref{t:maltcev:cel:1}`.
- `IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_isCloselySigmaCountablyCompact`,
  `IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_countablyCompactSpace`: Corollary
  `\ref{c:maltcev:cel:1}`.

## Source correspondence

- `maltcev.tex`:
  - Lines 1--10 (`\pUs/`): `HasPropertyUs`, `hasPropertyUs_iff`.
  - Lines 16--18 (`\label{p:maltcev:cel:1}`): `IsSigmaSpace.hasPropertyUs` (via
    `hasPropertyUs_of_countable_network`).
  - Lines 79--82 (`\label{p:maltcev:cel:2}`):
    `IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_hasPropertyUs`.
  - Lines 186--189 (`\label{t:maltcev:cel:1}`):
    `IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_isSigmaSpace`.
  - Lines 191--194 (`\label{c:maltcev:cel:1}`):
    `IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_isCloselySigmaCountablyCompact`,
    `IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_countablyCompactSpace`.

## Formalization notes

- Only Proposition `\ref{p:maltcev:cel:1}` and Theorem `\ref{t:maltcev:cel:1}`
  (`maltcev.tex:16-18, 186-189`) require the Russian-school $T_1$ convention inherited from
  Statement `\ref{a:maltcev:cel:1}` (since a closely $\sigma$-countably compact or countably
  compact space admits a countable network modulo closed countably compact sets directly without
  $T_1$, Corollary `\ref{c:maltcev:cel:1}` holds for all `RegularSpace` without `[T1Space X]`);
  counterexamples without $T_1$ and non-vacuity witnesses are documented in
  `Papers/arxiv-2306.06241/README.md` and `Examples.lean`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2306_06241

/-- A topological space $X$ satisfies property $\mathrm{(U_s)}$ if for every $\omega_1$-indexed
family $\{x_\alpha : \alpha < \omega_1\} \subseteq X$ and every sequence $\{\mathcal{F}_\alpha :
\alpha < \omega_1\}$ of countable families of closed subsets of $X$, there exist $\beta < \omega_1$
and $y \in \overline{\{x_\alpha : \alpha < \beta\}}$ such that for all $\gamma < \beta$ and all
$F \in \mathcal{F}_\gamma$, $x_\beta \in F \implies y \in F$. -/
def HasPropertyUs (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : TopologicalSpace.FirstUncountableOrdinal → X)
    (ℱ : TopologicalSpace.FirstUncountableOrdinal → Set (Set X)),
    (∀ α, (ℱ α).Countable) →
    (∀ α, ∀ F ∈ ℱ α, IsClosed F) →
    ∃ β : TopologicalSpace.FirstUncountableOrdinal,
      ∃ y ∈ closure ({z : X | ∃ α < β, x α = z}),
        ∀ γ < β, ∀ F ∈ ℱ γ, x β ∈ F → y ∈ F

/-- Unfolding equivalence for `HasPropertyUs`. -/
@[simp, grind =]
theorem hasPropertyUs_iff {X : Type*} [TopologicalSpace X] :
    HasPropertyUs X ↔
      ∀ (x : TopologicalSpace.FirstUncountableOrdinal → X)
        (ℱ : TopologicalSpace.FirstUncountableOrdinal → Set (Set X)),
        (∀ α, (ℱ α).Countable) →
        (∀ α, ∀ F ∈ ℱ α, IsClosed F) →
        ∃ β : TopologicalSpace.FirstUncountableOrdinal,
          ∃ y ∈ closure ({z : X | ∃ α < β, x α = z}),
            ∀ γ < β, ∀ F ∈ ℱ γ, x β ∈ F → y ∈ F :=
  Iff.rfl

private abbrev Ω₁ := TopologicalSpace.FirstUncountableOrdinal

private lemma succ_lt_omega1_ord {α : Ordinal.{0}}
    (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    Order.succ α < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
  (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt hα

private lemma countable_lt_omega1 (β : Ω₁) : ({α : Ω₁ | α < β}).Countable := by
  have hlt : β.1 < (Cardinal.aleph 1 : Cardinal.{0}).ord := β.2
  have hcard : (β.1).card < Cardinal.aleph 1 := Cardinal.lt_ord.1 hlt
  have hle : (β.1).card ≤ Cardinal.aleph0 :=
    Order.lt_succ_iff.1 (by simpa [Cardinal.succ_aleph0] using hcard)
  have hmk : Cardinal.mk ↥(Set.Iio β.1) ≤ Cardinal.aleph0 := by
    rw [Ordinal.cardinalMk_Iio]
    calc
      Cardinal.lift.{1, 0} (β.1).card ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 :=
        Cardinal.lift_le.2 hle
      _ = Cardinal.aleph0 := Cardinal.lift_aleph0
  have hcntIio : Countable ↥(Set.Iio β.1) := Cardinal.mk_le_aleph0_iff.1 hmk
  let inj : {α : Ω₁ | α < β} → ↥(Set.Iio β.1) := fun α ↦ ⟨α.1.1, α.2⟩
  have hinj : Function.Injective inj := fun a b hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun u : ↥(Set.Iio β.1) ↦ u.1) hab))
  have hcntSub : Countable {α : Ω₁ | α < β} := hinj.countable
  exact Set.to_countable _

private lemma exists_sup_lt_omega1 {ι : Type*} [Countable ι] (f : ι → Ω₁) :
    ∃ β : Ω₁, ∀ i : ι, f i < β := by
  classical
  have := Encodable.ofCountable ι
  let g : ℕ → Ordinal.{0} := fun n ↦
    if h : ∃ i : ι, Encodable.encode i = n then Order.succ (f (Classical.choose h)).1 else 0
  have hg : ∀ n : ℕ, g n < Ordinal.omega 1 := by
    intro n
    dsimp only [g]
    split_ifs with h
    · rw [← Cardinal.ord_aleph]
      exact succ_lt_omega1_ord (f (Classical.choose h)).2
    · exact Ordinal.omega_pos 1
  have hbdd : (⨆ n : ℕ, g n) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    exact Ordinal.iSup_lt_omega_one hg
  refine ⟨⟨⨆ n : ℕ, g n, hbdd⟩, fun i ↦ ?_⟩
  change (f i).1 < ⨆ n : ℕ, g n
  let n := Encodable.encode i
  have hex : ∃ j : ι, Encodable.encode j = n := ⟨i, rfl⟩
  have hchoose_eq : Classical.choose hex = i :=
    Encodable.encode_injective (Classical.choose_spec hex)
  have hgn : g n = Order.succ (f i).1 := by
    simp [g, hex, hchoose_eq]
  exact lt_of_lt_of_le (Order.lt_succ (f i).1)
    (hgn ▸ Ordinal.le_iSup g n)

/-- Every regular space admitting a countable network modulo a cover by closed countably compact
sets satisfies property $\mathrm{(U_s)}$ (without requiring $T_1$). -/
theorem hasPropertyUs_of_countable_network {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {𝒞 𝒩₀ : Set (Set X)} (h𝒞 : ∀ C ∈ 𝒞, IsClosed C ∧ IsCountablyCompact C)
    (hcov : ⋃₀ 𝒞 = Set.univ) (h𝒩₀cnt : 𝒩₀.Countable)
    (hnet₀ : TopologicalSpace.IsNetworkMod 𝒩₀ 𝒞) :
    HasPropertyUs X := by
  classical
  intro x ℱ hℱcnt hℱcl
  -- Close `𝒩₀` under finite intersections while keeping it countable
  let 𝒩 : Set (Set X) :=
    Set.range (fun s : Finset 𝒩₀ ↦ ⋂ (S : s), (S.1.1 : Set X))
  have h𝒩cnt : 𝒩.Countable := by
    have := h𝒩₀cnt.to_subtype
    exact Set.countable_range _
  have h𝒩inter : ∀ A ∈ 𝒩, ∀ B ∈ 𝒩, A ∩ B ∈ 𝒩 := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
    refine ⟨s₁ ∪ s₂, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h ↦ ⟨fun S ↦ h ⟨S.1, Finset.mem_union_left s₂ S.2⟩,
                    fun S ↦ h ⟨S.1, Finset.mem_union_right s₁ S.2⟩⟩,
      fun ⟨h1, h2⟩ ⟨S, hS⟩ ↦
        (Finset.mem_union.1 hS).elim (fun h ↦ h1 ⟨S, h⟩) (fun h ↦ h2 ⟨S, h⟩)⟩
  have h𝒩univ : (Set.univ : Set X) ∈ 𝒩 :=
    ⟨∅, by ext z; simp⟩
  have hnet : TopologicalSpace.IsNetworkMod 𝒩 𝒞 := by
    intro C hC U hUo hCU
    obtain ⟨S, hS, hCS, hSU⟩ := hnet₀ hC hUo hCU
    exact ⟨S, ⟨{⟨S, hS⟩}, by ext z; simp⟩, hCS, hSU⟩
  -- Define `Fstar γ` = finite nonempty intersections of sets in `⋃ α < γ, ℱ α`
  let Fstar (γ : Ω₁) : Set (Set X) :=
    {F : Set X | ∃ (s : Finset (Set X)), (∀ A ∈ s, ∃ α < γ, A ∈ ℱ α) ∧
      F = ⋂ A ∈ s, A ∧ F.Nonempty}
  have hFstar_cnt : ∀ γ : Ω₁, (Fstar γ).Countable := by
    intro γ
    have hγcnt := countable_lt_omega1 γ
    have := hγcnt.to_subtype
    let Uγ : Set (Set X) := ⋃ (α : {α : Ω₁ | α < γ}), ℱ α.1
    have hUγcnt : Uγ.Countable := Set.countable_iUnion fun α ↦ hℱcnt α.1
    have := hUγcnt.to_subtype
    let f : Finset Uγ → Set X := fun s ↦ ⋂ (A : s), (A.1.1 : Set X)
    refine (Set.countable_range f).mono ?_
    rintro F ⟨s, hs, rfl, _⟩
    have hsub : ∀ A ∈ s, A ∈ Uγ := fun A hA ↦ by
      obtain ⟨α, hαγ, hAα⟩ := hs A hA
      exact Set.mem_iUnion.2 ⟨⟨α, hαγ⟩, hAα⟩
    refine ⟨s.attach.image fun A ↦ ⟨A.1, hsub A.1 A.2⟩, ?_⟩
    ext z
    simp only [f, Set.mem_iInter, Subtype.forall, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists]
    exact ⟨fun h A hA ↦ h A (hsub A hA) ⟨A, hA, rfl⟩,
      fun h A _ ⟨B, hB, hBA⟩ ↦ by
        have hBA' : B = A := congrArg Subtype.val hBA
        rw [← hBA']
        exact h B hB⟩
  have hFstar_inter : ∀ γ : Ω₁, ∀ A ∈ Fstar γ, ∀ B ∈ Fstar γ, (A ∩ B).Nonempty →
      A ∩ B ∈ Fstar γ := by
    rintro γ A ⟨s₁, hs₁, rfl, _⟩ B ⟨s₂, hs₂, rfl, _⟩ hne
    refine ⟨s₁ ∪ s₂, fun C hC ↦ ?_, ?_, hne⟩
    · rcases Finset.mem_union.1 hC with hC₁ | hC₂
      · exact hs₁ C hC₁
      · exact hs₂ C hC₂
    · ext z
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ C hC ↦ hC.elim (h1 C) (h2 C),
        fun h ↦ ⟨fun C hC ↦ h C (Or.inl hC), fun C hC ↦ h C (Or.inr hC)⟩⟩
  -- Recursive step `nextOrdinal γ` choosing witnesses for all `(S, F) ∈ 𝒩 × Fstar γ`
  let nextOrdinal (γ : Ω₁) : Ω₁ := by
    have := h𝒩cnt.to_subtype
    have := (hFstar_cnt γ).to_subtype
    let pick : 𝒩 × Fstar γ → Ω₁ := fun p ↦
      if h : ∃ α : Ω₁, x α ∈ p.1.1 ∩ p.2.1 then Classical.choose h else γ
    exact Classical.choose (exists_sup_lt_omega1 pick)
  have hnext_gt : ∀ (γ : Ω₁) (S : 𝒩) (F : Fstar γ) (α : Ω₁),
      x α ∈ S.1 ∩ F.1 → ∃ α' < nextOrdinal γ, x α' ∈ S.1 ∩ F.1 := by
    intro γ S F α hα
    have := h𝒩cnt.to_subtype
    have := (hFstar_cnt γ).to_subtype
    let pick : 𝒩 × Fstar γ → Ω₁ := fun p ↦
      if h : ∃ β : Ω₁, x β ∈ p.1.1 ∩ p.2.1 then Classical.choose h else γ
    have hsup := Classical.choose_spec (exists_sup_lt_omega1 pick)
    have hex : ∃ β : Ω₁, x β ∈ S.1 ∩ F.1 := ⟨α, hα⟩
    have hpick_eq : pick (S, F) = Classical.choose hex := dite_eq_left hex
    refine ⟨Classical.choose hex, ?_, Classical.choose_spec hex⟩
    rw [← hpick_eq]
    exact hsup (S, F)
  let β₀ : Ω₁ := ⟨0, by rw [Cardinal.ord_aleph]; exact Ordinal.omega_pos 1⟩
  let βseq : ℕ → Ω₁ := Nat.rec β₀ fun _ γ ↦
    max (nextOrdinal γ) ⟨Order.succ γ.1, succ_lt_omega1_ord γ.2⟩
  have hβ_lt_succ : ∀ n : ℕ, βseq n < βseq (n + 1) := by
    intro n
    have h1 : βseq n < ⟨Order.succ (βseq n).1, succ_lt_omega1_ord (βseq n).2⟩ :=
      Subtype.coe_lt_coe.1 (Order.lt_succ (βseq n).1)
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  have hβ_mono : Monotone βseq := monotone_nat_of_le_succ fun n ↦ (hβ_lt_succ n).le
  have hβ_bdd : (⨆ n : ℕ, (βseq n).1) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    simpa [Cardinal.ord_aleph] using
      Ordinal.iSup_lt_omega_one fun n ↦ by
        rw [← Cardinal.ord_aleph]
        exact (βseq n).2
  let β : Ω₁ := ⟨⨆ n : ℕ, (βseq n).1, hβ_bdd⟩
  have hβseq_lt_β : ∀ n : ℕ, βseq n < β := fun n ↦
    lt_of_lt_of_le (hβ_lt_succ n) (Ordinal.le_iSup (fun k ↦ (βseq k).1) (n + 1))
  have hlt_β_ex : ∀ γ < β, ∃ n : ℕ, γ < βseq n := by
    intro γ hγβ
    obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff).1 hγβ
    exact ⟨n, hn⟩
  -- Pick `C ∈ 𝒞` containing `x β` and enumerate `{S ∈ 𝒩 | C ⊆ S}` and `{F ∈ Fstar β | x β ∈ F}`
  have hxβ_cov : x β ∈ ⋃₀ 𝒞 := by rw [hcov]; exact Set.mem_univ _
  obtain ⟨C, hC, hxβC⟩ := Set.mem_sUnion.1 hxβ_cov
  let 𝒩_C : Set (Set X) := {S ∈ 𝒩 | C ⊆ S}
  have h𝒩_C_ne : 𝒩_C.Nonempty := ⟨Set.univ, h𝒩univ, Set.subset_univ C⟩
  have h𝒩_C_cnt : 𝒩_C.Countable := h𝒩cnt.mono fun _ h ↦ h.1
  obtain ⟨S', hS'_enum⟩ := h𝒩_C_cnt.exists_eq_range h𝒩_C_ne
  let ℱ' : Set (Set X) := {F ∈ Fstar β | x β ∈ F}
  have huniv_Fβ : (Set.univ : Set X) ∈ Fstar β :=
    ⟨∅, by simp, by ext z; simp, ⟨x β, trivial⟩⟩
  have hℱ'_ne : ℱ'.Nonempty := ⟨Set.univ, huniv_Fβ, trivial⟩
  have hℱ'_cnt : ℱ'.Countable := by
    have hFβ_sub : Fstar β ⊆ ⋃ m : ℕ, Fstar (βseq m) := by
      rintro F ⟨s, hs, rfl, hne⟩
      have hex_m : ∃ m : ℕ, ∀ A ∈ s, ∃ α < βseq m, A ∈ ℱ α := by
        clear hne
        induction s using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | @insert A s hA ih =>
          obtain ⟨m₁, hm₁⟩ := ih (fun B hB ↦ hs B (Finset.mem_insert_of_mem hB))
          obtain ⟨α, hαβ, hAα⟩ := hs A (Finset.mem_insert_self A s)
          obtain ⟨m₂, hm₂⟩ := hlt_β_ex α hαβ
          refine ⟨max m₁ m₂, fun B hB ↦ ?_⟩
          rcases Finset.mem_insert.1 hB with rfl | hBs
          · exact ⟨α, lt_of_lt_of_le hm₂ (hβ_mono (le_max_right _ _)), hAα⟩
          · obtain ⟨γ, hγ, hBγ⟩ := hm₁ B hBs
            exact ⟨γ, lt_of_lt_of_le hγ (hβ_mono (le_max_left _ _)), hBγ⟩
      obtain ⟨m, hm⟩ := hex_m
      exact Set.mem_iUnion.2 ⟨m, s, hm, rfl, hne⟩
    exact ((Set.countable_iUnion fun m ↦ hFstar_cnt (βseq m)).mono hFβ_sub).mono fun _ h ↦ h.1
  obtain ⟨F', hF'_enum⟩ := hℱ'_cnt.exists_eq_range hℱ'_ne
  let Sn : ℕ → Set X := fun n ↦ ⋂ i ∈ Finset.range (n + 1), S' i
  let Fn : ℕ → Set X := fun n ↦ ⋂ i ∈ Finset.range (n + 1), F' i
  have hSn_prop : ∀ n : ℕ, Sn n ∈ 𝒩 ∧ C ⊆ Sn n := by
    intro n
    induction n with
    | zero =>
      have hm : S' 0 ∈ 𝒩_C := hS'_enum ▸ Set.mem_range_self 0
      exact ⟨by simpa [Sn] using hm.1, by simpa [Sn] using hm.2⟩
    | succ n ih =>
      have hm : S' (n + 1) ∈ 𝒩_C := hS'_enum ▸ Set.mem_range_self (n + 1)
      have heq : Sn (n + 1) = Sn n ∩ S' (n + 1) := by
        ext z
        simp only [Sn, Finset.range_add_one, Finset.mem_insert, Set.mem_iInter,
          Set.mem_inter_iff]
        constructor
        · intro h
          exact ⟨fun i hi ↦ h i (Or.inr hi), h (n + 1) (Or.inl rfl)⟩
        · rintro ⟨h1, h2⟩ i (rfl | hi)
          · exact h2
          · exact h1 i hi
      rw [heq]
      exact ⟨h𝒩inter _ ih.1 _ hm.1, Set.subset_inter ih.2 hm.2⟩
  have hFn_prop : ∀ n : ℕ, Fn n ∈ Fstar β ∧ x β ∈ Fn n := by
    intro n
    induction n with
    | zero =>
      have hm : F' 0 ∈ ℱ' := hF'_enum ▸ Set.mem_range_self 0
      exact ⟨by simpa [Fn] using hm.1, by simpa [Fn] using hm.2⟩
    | succ n ih =>
      have hm : F' (n + 1) ∈ ℱ' := hF'_enum ▸ Set.mem_range_self (n + 1)
      have heq : Fn (n + 1) = Fn n ∩ F' (n + 1) := by
        ext z
        simp only [Fn, Finset.range_add_one, Finset.mem_insert, Set.mem_iInter,
          Set.mem_inter_iff]
        constructor
        · intro h
          exact ⟨fun i hi ↦ h i (Or.inr hi), h (n + 1) (Or.inl rfl)⟩
        · rintro ⟨h1, h2⟩ i (rfl | hi)
          · exact h2
          · exact h1 i hi
      rw [heq]
      have hx_mem : x β ∈ Fn n ∩ F' (n + 1) := ⟨ih.2, hm.2⟩
      exact ⟨hFstar_inter β _ ih.1 _ hm.1 ⟨x β, hx_mem⟩, hx_mem⟩
  have hex_yn : ∀ n : ℕ, ∃ α < β, x α ∈ Sn n ∩ Fn n := by
    intro n
    obtain ⟨Fn_mem, hxFn⟩ := hFn_prop n
    rcases Fn_mem with ⟨s, hs, hFeq, hne⟩
    have hex_m : ∃ m : ℕ, ∀ A ∈ s, ∃ α < βseq m, A ∈ ℱ α := by
      clear hFeq hne
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert A s hA ih =>
        obtain ⟨m₁, hm₁⟩ := ih (fun B hB ↦ hs B (Finset.mem_insert_of_mem hB))
        obtain ⟨α, hαβ, hAα⟩ := hs A (Finset.mem_insert_self A s)
        obtain ⟨m₂, hm₂⟩ := hlt_β_ex α hαβ
        refine ⟨max m₁ m₂, fun B hB ↦ ?_⟩
        rcases Finset.mem_insert.1 hB with rfl | hBs
        · exact ⟨α, lt_of_lt_of_le hm₂ (hβ_mono (le_max_right _ _)), hAα⟩
        · obtain ⟨γ, hγ, hBγ⟩ := hm₁ B hBs
          exact ⟨γ, lt_of_lt_of_le hγ (hβ_mono (le_max_left _ _)), hBγ⟩
    obtain ⟨m, hm⟩ := hex_m
    have hFn_m : Fn n ∈ Fstar (βseq m) := ⟨s, hm, hFeq, hne⟩
    obtain ⟨α', hα'lt, hmem'⟩ :=
      hnext_gt (βseq m) ⟨Sn n, (hSn_prop n).1⟩ ⟨Fn n, hFn_m⟩ β
        ⟨(hSn_prop n).2 hxβC, hxFn⟩
    have hα'β : α' < β := lt_of_lt_of_le hα'lt ((le_max_left _ _).trans (hβseq_lt_β (m + 1)).le)
    exact ⟨α', hα'β, hmem'⟩
  choose αn hαn_lt hy_mem using hex_yn
  let yseq : ℕ → X := fun n ↦ x (αn n)
  have hy_sub_Xβ : ∀ n : ℕ, yseq n ∈ ({z : X | ∃ α < β, x α = z}) := fun n ↦ ⟨αn n, hαn_lt n, rfl⟩
  have hy_in_Fn : ∀ {k n : ℕ}, k ≤ n → yseq n ∈ Fn k := by
    intro k n hkn
    have hmem : yseq n ∈ Fn n := (hy_mem n).2
    simp only [Fn, Set.mem_iInter] at hmem ⊢
    intro i hi
    have hik : i < k + 1 := Finset.mem_range.1 hi
    exact hmem i (Finset.mem_range.2 (by omega))
  -- Show `yseq` has a cluster point `y ∈ C`
  have hex_cl_C : ∃ y ∈ C, MapClusterPt y atTop yseq := by
    by_cases hinfC : {n : ℕ | yseq n ∈ C}.Infinite
    · let sub : ℕ → ℕ := Nat.nth (fun n ↦ yseq n ∈ C)
      have hsub_mem : ∀ k : ℕ, yseq (sub k) ∈ C := fun k ↦ Nat.nth_mem_of_infinite hinfC k
      have hsub_mono : StrictMono sub := Nat.nth_strictMono hinfC
      obtain ⟨y, hyC, hy_cl⟩ := (h𝒞 C hC).2.seq_clusterPt (fun k ↦ yseq (sub k))
        (Filter.Eventually.of_forall hsub_mem)
      refine ⟨y, hyC, ?_⟩
      exact hy_cl.clusterPt.mono (Filter.map_mono hsub_mono.tendsto_atTop)
    · rw [Set.not_infinite] at hinfC
      obtain ⟨N₀, hN₀⟩ := hinfC.bddAbove.exists_ge 0
      have hnotC : ∀ n ≥ N₀ + 1, yseq n ∉ C := by
        intro n hn hnC
        have hle := hN₀.2 n hnC
        omega
      let D : Set X := Set.range (fun k : ℕ ↦ yseq (k + (N₀ + 1)))
      have hex_inC : ∃ y ∈ C, MapClusterPt y atTop (fun k : ℕ ↦ yseq (k + (N₀ + 1))) := by
        by_contra hno_inC
        push Not at hno_inC
        have hC_sub : C ⊆ (closure D)ᶜ := by
          intro c hcC hclD
          have hno_c := hno_inC c hcC
          rw [MapClusterPt, clusterPt_iff_nonempty] at hno_c
          push Not at hno_c
          obtain ⟨U, hUc, V, hV_atTop, hdisj_UV⟩ := hno_c
          rw [Filter.mem_map, Filter.mem_atTop_sets] at hV_atTop
          obtain ⟨M, hM⟩ := hV_atTop
          let F₀ : Set X := ⋃ k ∈ Finset.range M, closure ({yseq (k + (N₀ + 1))} : Set X)
          have hF₀_cl : IsClosed F₀ := isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
          have hcF₀ : c ∉ F₀ := by
            intro hmem
            simp only [F₀, Set.mem_iUnion, Finset.mem_range, exists_prop] at hmem
            obtain ⟨k, _, hck⟩ := hmem
            have hinsep : Inseparable (yseq (k + (N₀ + 1))) c :=
              (specializes_iff_mem_closure.2 hck).inseparable
            have hyC : yseq (k + (N₀ + 1)) ∈ C := by
              by_contra hyNot
              exact ((hinsep.mem_open_iff (h𝒞 C hC).1.isOpen_compl).1 hyNot) hcC
            exact hnotC (k + (N₀ + 1)) (by omega) hyC
          have hnhds_c : U ∩ F₀ᶜ ∈ 𝓝 c :=
            Filter.inter_mem hUc (hF₀_cl.isOpen_compl.mem_nhds hcF₀)
          obtain ⟨_, ⟨hwU, hwF₀⟩, k, rfl⟩ := mem_closure_iff_nhds.1 hclD (U ∩ F₀ᶜ) hnhds_c
          by_cases hkM : k < M
          · apply hwF₀
            simp only [F₀, Set.mem_iUnion, Finset.mem_range, exists_prop]
            exact ⟨k, hkM, subset_closure (Set.mem_singleton _)⟩
          · have hk_ge : M ≤ k := Nat.not_lt.1 hkM
            have hmemV : yseq (k + (N₀ + 1)) ∈ V := hM k hk_ge
            exact (Set.disjoint_iff_inter_eq_empty.2 hdisj_UV).notMem_of_mem_left hwU hmemV
        obtain ⟨S, hS, hCS, hSDc⟩ := hnet hC isClosed_closure.isOpen_compl hC_sub
        have hS_in : S ∈ 𝒩_C := ⟨hS, hCS⟩
        rw [hS'_enum] at hS_in
        obtain ⟨i₀, hi₀⟩ := hS_in
        have hm : yseq (i₀ + (N₀ + 1)) ∈ Sn (i₀ + (N₀ + 1)) := (hy_mem _).1
        simp only [Sn, Set.mem_iInter] at hm
        have hmem_Si₀ : yseq (i₀ + (N₀ + 1)) ∈ S := by
          rw [← hi₀]
          exact hm i₀ (Finset.mem_range.2 (by omega))
        exact hSDc hmem_Si₀ (subset_closure ⟨i₀, rfl⟩)
      obtain ⟨y, hyC, hy_cl⟩ := hex_inC
      refine ⟨y, hyC, ?_⟩
      exact hy_cl.clusterPt.mono (Filter.map_mono (tendsto_add_atTop_nat (N₀ + 1)))
  obtain ⟨y, _, hy_cl⟩ := hex_cl_C
  refine ⟨β, y, ?_, fun γ hγβ F hFγ hxβF ↦ ?_⟩
  · rw [mem_closure_iff_clusterPt]
    exact hy_cl.clusterPt.mono (tendsto_principal.2 (Filter.Eventually.of_forall hy_sub_Xβ))
  · have hF_cl : IsClosed F := hℱcl γ F hFγ
    have hF_in_Fβ : F ∈ Fstar β := by
      refine ⟨{F}, ?_, by simp, ⟨x β, hxβF⟩⟩
      rintro A hA
      rw [Finset.mem_singleton.1 hA]
      exact ⟨γ, hγβ, hFγ⟩
    have hF_in_ℱ' : F ∈ ℱ' := ⟨hF_in_Fβ, hxβF⟩
    rw [hF'_enum] at hF_in_ℱ'
    obtain ⟨k, hk⟩ := hF_in_ℱ'
    have hmem_map : F ∈ Filter.map yseq atTop := by
      rw [Filter.mem_map, Filter.mem_atTop_sets]
      refine ⟨k, fun n hn ↦ ?_⟩
      have hFn := hy_in_Fn hn
      simp only [Fn, Set.mem_iInter] at hFn
      rw [← hk]
      exact hFn k (Finset.mem_range.2 (Nat.lt_succ_self k))
    rw [isClosed_iff_clusterPt] at hF_cl
    exact hF_cl y (hy_cl.clusterPt.mono (tendsto_principal.2 hmem_map))

/-- **Proposition `\ref{p:maltcev:cel:1}`**: every regular $T_1$ $\Sigma$-space with countable
extent satisfies property $\mathrm{(U_s)}$. -/
theorem IsSigmaSpace.hasPropertyUs {X : Type*} [TopologicalSpace X] [RegularSpace X] [T1Space X]
    (hSigma : IsSigmaSpace X) (hExt : HasCountableExtent X) :
    HasPropertyUs X := by
  obtain ⟨𝒞, 𝒩₀, h𝒞, hcov, h𝒩₀cnt, hnet₀⟩ :=
    (isSigmaSpace_and_hasCountableExtent_iff_countable_network (X := X)).1 ⟨hSigma, hExt⟩
  exact hasPropertyUs_of_countable_network h𝒞 hcov h𝒩₀cnt hnet₀

private lemma exists_open_nhds_closure_subset_of_regularSpace {X : Type*} [TopologicalSpace X]
    [RegularSpace X] {x : X} {U : Set X} (hUo : IsOpen U) (hxU : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U := by
  obtain ⟨V, hVo, hxV, hVcl⟩ :=
    isCompact_singleton.exists_isOpen_closure_subset
      (hUo.mem_nhdsSet.2 (Set.singleton_subset_iff.2 hxU))
  exact ⟨V, hVo, hxV (Set.mem_singleton x), hVcl⟩

/-- **Proposition `\ref{p:maltcev:cel:2}`**: every regular space admitting a separately continuous
Mal'tsev operation and satisfying property $\mathrm{(U_s)}$ is $\omega$-cellular. -/
theorem IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_hasPropertyUs {X : Type*}
    [TopologicalSpace X] [RegularSpace X] {M : X → X → X → X}
    (hM : IsSeparatelyContinuousMaltsevOp M) (hUs : HasPropertyUs X) :
    IsOmegaCellular X := by
  classical
  obtain ⟨hM_op, hM_c1, hM_c2, hM_c3⟩ := hM
  by_contra hnot
  rw [isOmegaCellular_iff] at hnot
  push Not at hnot
  obtain ⟨ℒ, hℒgd, hℒnot⟩ := hnot
  have hex_next : ∀ (β : Ω₁) (prev : ∀ α < β, Set X),
      (∀ α (h : α < β), prev α h ∈ ℒ) →
      ∃ S ∈ ℒ, (S \ closure (⋃ α : {α : Ω₁ // α < β}, prev α.1 α.2)).Nonempty := by
    intro β prev hprev
    have hcnt := countable_lt_omega1 β
    have := hcnt.to_subtype
    let ℳ : Set (Set X) := Set.range (fun α : {α : Ω₁ // α < β} ↦ prev α.1 α.2)
    have hℳcnt : ℳ.Countable := Set.countable_range _
    have hℳsub : ℳ ⊆ ℒ := by
      rintro _ ⟨α, rfl⟩
      exact hprev α.1 α.2
    have hneq := hℒnot ℳ hℳsub hℳcnt
    rw [← Set.sUnion_range]
    by_contra hnone
    push Not at hnone
    apply hneq
    refine Set.Subset.antisymm ?_ (closure_mono (Set.sUnion_mono hℳsub))
    have hsub : ⋃₀ ℒ ⊆ closure (⋃₀ ℳ) := by
      rintro z ⟨S, hSL, hzS⟩
      by_contra hzcl
      exact Set.eq_empty_iff_forall_notMem.1 (hnone S hSL) z ⟨hzS, hzcl⟩
    simpa [closure_closure] using closure_mono hsub
  let Kpair : Ω₁ → {S : Set X // S ∈ ℒ} :=
    WellFounded.fix (wellFounded_lt (α := Ω₁)) fun β prev ↦
      let hex := hex_next β (fun α h ↦ (prev α h).1) (fun α h ↦ (prev α h).2)
      ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  let K' : Ω₁ → Set X := fun β ↦ (Kpair β).1
  have hK'gd : ∀ β : Ω₁, IsGδ (K' β) := fun β ↦ hℒgd (Kpair β).1 (Kpair β).2
  have hK'not : ∀ β : Ω₁, (K' β \ closure (⋃ α < β, K' α)).Nonempty := by
    intro β
    have hfix : Kpair β =
        let hex := hex_next β (fun α h ↦ (Kpair α).1) (fun α h ↦ (Kpair α).2)
        ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩ :=
      WellFounded.fix_eq (wellFounded_lt (α := Ω₁)) _ β
    have hspec := (Classical.choose_spec
      (hex_next β (fun α h ↦ (Kpair α).1) (fun α h ↦ (Kpair α).2))).2
    have hval : K' β = Classical.choose
        (hex_next β (fun α h ↦ (Kpair α).1) (fun α h ↦ (Kpair α).2)) :=
      congrArg Subtype.val hfix
    rw [hval]
    convert hspec using 3
    ext z
    simp [K']
  choose x hxK' using hK'not
  -- For each `β`, represent `K' β = ⋂ n, G β n` and build nested open neighborhoods `U β n`
  have hG_ex : ∀ β : Ω₁, ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ K' β = ⋂ n, G n := fun β ↦
    (isGδ_iff_eq_iInter_nat).1 (hK'gd β)
  choose G hGo hK'G using hG_ex
  have hU_step : ∀ (β : Ω₁) (n : ℕ) (W : Set X), IsOpen W → x β ∈ W →
      ∃ V : Set X, IsOpen V ∧ x β ∈ V ∧ closure V ⊆ W ∩ G β (n + 1) := by
    intro β n W hWo hxW
    have hxG : x β ∈ G β (n + 1) := by
      have hm := (hxK' β).1
      rw [hK'G β] at hm
      exact Set.mem_iInter.1 hm (n + 1)
    exact exists_open_nhds_closure_subset_of_regularSpace (hWo.inter (hGo β (n + 1))) ⟨hxW, hxG⟩
  let U0 (β : Ω₁) : {V : Set X // IsOpen V ∧ x β ∈ V ∧ closure V ⊆ G β 0} := by
    have hxG0 : x β ∈ G β 0 := by
      have hm := (hxK' β).1
      rw [hK'G β] at hm
      exact Set.mem_iInter.1 hm 0
    have hex := exists_open_nhds_closure_subset_of_regularSpace (hGo β 0) hxG0
    exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let Useq (β : Ω₁) : ℕ → {V : Set X // IsOpen V ∧ x β ∈ V} :=
    Nat.rec ⟨(U0 β).1, (U0 β).2.1, (U0 β).2.2.1⟩ fun n prev ↦
      let hex := hU_step β n prev.1 prev.2.1 prev.2.2
      ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1⟩
  let U (β : Ω₁) (n : ℕ) : Set X := (Useq β n).1
  have hUo : ∀ β n, IsOpen (U β n) := fun β n ↦ (Useq β n).2.1
  have hxU : ∀ β n, x β ∈ U β n := fun β n ↦ (Useq β n).2.2
  have hUcl : ∀ β n, closure (U β (n + 1)) ⊆ U β n := by
    intro β n
    have hex := hU_step β n (Useq β n).1 (Useq β n).2.1 (Useq β n).2.2
    exact (Classical.choose_spec hex).2.2.trans Set.inter_subset_left
  let K (β : Ω₁) : Set X := ⋂ n : ℕ, U β n
  have hKsub : ∀ β, K β ⊆ K' β := by
    intro β z hz
    rw [hK'G β, Set.mem_iInter]
    intro n
    have hzn := Set.mem_iInter.1 hz n
    cases n with
    | zero => exact (U0 β).2.2.2 (subset_closure hzn)
    | succ n =>
      have hex := hU_step β n (Useq β n).1 (Useq β n).2.1 (Useq β n).2.2
      exact ((Classical.choose_spec hex).2.2 (subset_closure hzn)).2
  have hxnotK : ∀ β : Ω₁, x β ∉ closure (⋃ α < β, K α) := by
    intro β hxcl
    apply (hxK' β).2
    refine closure_mono (fun z hz ↦ ?_) hxcl
    obtain ⟨α, hαβ, hzK⟩ := Set.mem_iUnion₂.1 hz
    exact Set.mem_iUnion₂.2 ⟨α, hαβ, hKsub α hzK⟩
  -- Define `h α γ z := M z (x α) (x γ)` and apply `HasPropertyUs`
  let h (α γ : Ω₁) (z : X) : X := M z (x α) (x γ)
  have hh_cont : ∀ α γ, Continuous (h α γ) := fun α γ ↦ hM_c1 (x α) (x γ)
  let ℱ (β : Ω₁) : Set (Set X) :=
    Set.range (fun p : {α : Ω₁ // α ≤ β} × {γ : Ω₁ // γ ≤ β} × ℕ ↦
      (h p.1.1 p.2.1.1) ⁻¹' (U p.2.1.1 p.2.2)ᶜ)
  have hℱcnt : ∀ β : Ω₁, (ℱ β).Countable := by
    intro β
    have hle_cnt : ({α : Ω₁ | α ≤ β}).Countable := by
      have heq : {α : Ω₁ | α ≤ β} = {α : Ω₁ | α < β} ∪ {β} := by
        ext α
        simp [le_iff_lt_or_eq, or_comm]
      rw [heq]
      exact (countable_lt_omega1 β).union (Set.countable_singleton β)
    have := hle_cnt.to_subtype
    exact Set.countable_range _
  have hℱcl : ∀ β : Ω₁, ∀ F ∈ ℱ β, IsClosed F := by
    rintro β _ ⟨⟨α, γ, n⟩, rfl⟩
    exact (hUo γ.1 n).isClosed_compl.preimage (hh_cont α.1 γ.1)
  obtain ⟨β, y, hy_cl, hy_imp⟩ := hUs x ℱ hℱcnt hℱcl
  have hPβ : ∀ α < β, ∀ γ < β, ∀ n : ℕ,
      h α γ (x β) ∉ U γ n → h α γ y ∉ U γ n := by
    intro α hαβ γ hγβ n hnot
    let δ : Ω₁ := max α γ
    have hδβ : δ < β := max_lt hαβ hγβ
    have hF_mem : (h α γ) ⁻¹' (U γ n)ᶜ ∈ ℱ δ :=
      ⟨⟨⟨α, le_max_left α γ⟩, ⟨γ, le_max_right α γ⟩, n⟩, rfl⟩
    exact hy_imp δ hδβ _ hF_mem hnot
  -- Claim: `y_γ := M (x β) y (x γ) ∈ K γ` for all `γ < β`
  have hyγ_mem : ∀ γ < β, M (x β) y (x γ) ∈ K γ := by
    intro γ hγβ
    rw [Set.mem_iInter]
    intro n
    by_contra hnotUn
    let W₁ : Set X := (fun z : X ↦ M y z (x γ)) ⁻¹' (U γ (n + 1))
    let W₂ : Set X := (fun z : X ↦ M (x β) z (x γ)) ⁻¹' (closure (U γ (n + 1)))ᶜ
    have hW₁o : IsOpen W₁ := (hUo γ (n + 1)).preimage (hM_c2 y (x γ))
    have hW₂o : IsOpen W₂ := isClosed_closure.isOpen_compl.preimage (hM_c2 (x β) (x γ))
    have hyW₁ : y ∈ W₁ := by
      change M y y (x γ) ∈ U γ (n + 1)
      rw [(hM_op (x γ) y).2]
      exact hxU γ (n + 1)
    have hyW₂ : y ∈ W₂ := by
      change M (x β) y (x γ) ∉ closure (U γ (n + 1))
      exact fun hcl ↦ hnotUn (hUcl γ n hcl)
    obtain ⟨_, ⟨hxW₁, hxW₂⟩, α, hαβ, rfl⟩ :=
      mem_closure_iff.1 hy_cl (W₁ ∩ W₂) (hW₁o.inter hW₂o) ⟨hyW₁, hyW₂⟩
    have h1 : h α γ y ∈ U γ (n + 1) := hxW₁
    have h2 : h α γ (x β) ∉ U γ (n + 1) := fun hm ↦ hxW₂ (subset_closure hm)
    exact hPβ α hαβ γ hγβ (n + 1) h2 h1
  -- Conclude `x β = M (x β) y y ∈ closure (⋃ γ < β, K γ)`, contradiction
  let g : X → X := fun z ↦ M (x β) y z
  have hg_cont : Continuous g := hM_c3 (x β) y
  have hgxβ : g y = x β := (hM_op (x β) y).1
  have himg_mem : x β ∈ g '' closure ({z : X | ∃ α < β, x α = z}) := ⟨y, hy_cl, hgxβ⟩
  have hsub_cl : g '' closure ({z : X | ∃ α < β, x α = z}) ⊆ closure (⋃ γ < β, K γ) := by
    refine (image_closure_subset_closure_image hg_cont).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨γ, hγβ, rfl⟩, rfl⟩
    exact Set.mem_iUnion₂.2 ⟨γ, hγβ, hyγ_mem γ hγβ⟩
  exact hxnotK β (hsub_cl himg_mem)

/-- **Theorem `\ref{t:maltcev:cel:1}`**: every regular $T_1$ $\Sigma$-space with countable extent
admitting a separately continuous Mal'tsev operation is $\omega$-cellular. -/
theorem IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_isSigmaSpace {X : Type*}
    [TopologicalSpace X] [RegularSpace X] [T1Space X] {M : X → X → X → X}
    (hM : IsSeparatelyContinuousMaltsevOp M) (hSigma : IsSigmaSpace X)
    (hExt : HasCountableExtent X) : IsOmegaCellular X :=
  hM.isOmegaCellular_of_hasPropertyUs (hSigma.hasPropertyUs hExt)

/-- **Corollary `\ref{c:maltcev:cel:1}` (closely $\sigma$-countably compact case)**: every regular
closely $\sigma$-countably compact space admitting a separately continuous Mal'tsev operation is
$\omega$-cellular (without requiring $T_1$). -/
theorem IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_isCloselySigmaCountablyCompact
    {X : Type*} [TopologicalSpace X] [RegularSpace X] {M : X → X → X → X}
    (hM : IsSeparatelyContinuousMaltsevOp M) (hX : IsCloselySigmaCountablyCompact X) :
    IsOmegaCellular X := by
  obtain ⟨𝒞, 𝒩₀, h𝒞, hcov, h𝒩₀cnt, hnet₀⟩ := hX.exists_countable_network
  exact hM.isOmegaCellular_of_hasPropertyUs
    (hasPropertyUs_of_countable_network h𝒞 hcov h𝒩₀cnt hnet₀)

/-- **Corollary `\ref{c:maltcev:cel:1}` (countably compact case)**: every regular countably compact
space admitting a separately continuous Mal'tsev operation is $\omega$-cellular (without requiring
$T_1$). -/
theorem IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_countablyCompactSpace
    {X : Type*} [TopologicalSpace X] [RegularSpace X] [CountablyCompactSpace X]
    {M : X → X → X → X} (hM : IsSeparatelyContinuousMaltsevOp M) : IsOmegaCellular X :=
  hM.isOmegaCellular_of_isCloselySigmaCountablyCompact
    (CountablyCompactSpace.isCloselySigmaCountablyCompact X)

end Papers.arxiv_2306_06241
