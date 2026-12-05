module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingguo Li, Hualin Miao, "The core
   compactly generated topology", arXiv:2305.00372, https://arxiv.org/abs/2305.00372v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_00372/README.md.
-/

public import PaperLib.Topology.Convenient.CoreCompactGenerated
public import PaperLib.Topology.DomainTopology.WellFilterification
import Mathlib.Topology.Order.ScottTopology
import PaperLib.Order.Domain.ChainComplete
import PaperLib.Topology.Order.ScottLawson
import PaperLib.Topology.DomainTopology.Rudin
import PaperLib.Topology.DomainTopology.HSober

/-!
# Section 3: The Core Compactly Generated Topology of Sober Spaces

Formalizes the general results of Section 3 of Qingguo Li and Hualin Miao,
*"The core compactly generated topology"* (`arXiv:2305.00372`):

- `remark_transfinite`: a subset of a dcpo that is upward-closed and inaccessible by suprema of
  well-ordered chains is Scott open.
- `lemma_scott`: for any monotone convergence ($d$-)space $X$, the core compactly generated
  topology $\mathcal{C}X$ is contained in the Scott topology of $X$ under its specialization order.
- `StandardSobrification` and `proposition_core`: if $\Sigma P$ is a well-filtered non-sober dcpo
  whose irreducible closed sets are $\{\downarrow x \mid x \in P\} \cup \{P\}$, then the core
  compactly generated topology on the standard sobrification $P^s$ coincides with the Scott
  topology of $(\mathbf{IRR}(P), \subseteq)$.

## Source correspondence

-  (`main.tex`, lines 121–131):
  `Papers.arxiv_2305_00372.remark_transfinite`.
-  (`main.tex`, lines 135–140):
  `Papers.arxiv_2305_00372.lemma_scott`.
- Standard sobrification (`main.tex`, lines 145–150):
  `Papers.arxiv_2305_00372.StandardSobrification`,
  `Papers.arxiv_2305_00372.standardSobrificationUnit`.
-  (`main.tex`, lines 152–161):
  `Papers.arxiv_2305_00372.proposition_core`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_00372

open Topology TopologicalSpace

public section

section TransfiniteAndScott

universe u

/-- Let $L$ be a dcpo. If an upper set $U$ of $L$ satisfies $\sup C \in U \implies
C \cap U \neq \emptyset$ for every nonempty well-ordered chain $C$ of $L$, then $U$ is Scott
open. -/
theorem remark_transfinite {L : Type u} [PartialOrder L] [Order.IsDirectedComplete L]
    {U : Set L} (hup : IsUpperSet U)
    (hwo : ∀ ⦃C : Set L⦄, C.Nonempty → IsChain (· ≤ ·) C → C.WellFoundedOn (· < ·) →
      ∀ ⦃u : L⦄, IsLUB C u → u ∈ U → (C ∩ U).Nonempty) :
    @IsOpen L (Topology.scott L Set.univ) U :=
  Topology.IsScott.isOpen_of_wellOrderedChain hup hwo

/-- Helper structure representing the closure under subset suprema of a nonempty well-ordered
chain `C` inside a directed-complete partial order. -/
private structure ChainClosure {α : Type u} [PartialOrder α] [Order.IsDirectedComplete α]
    (C : Set α) (c₀ : α) where
  val : α
  mem : val = c₀ ∨ ∃ E ⊆ C, E.Nonempty ∧ IsLUB E val

private instance instPartialOrderChainClosure {α : Type u} [PartialOrder α]
    [Order.IsDirectedComplete α] {C : Set α} {c₀ : α} : PartialOrder (ChainClosure C c₀) where
  le a b := a.val ≤ b.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm a b h₁ h₂ := by
    cases a; cases b
    simp only [ChainClosure.mk.injEq]
    exact le_antisymm h₁ h₂

private lemma chainClosure_bot_le {α : Type u} [PartialOrder α] [Order.IsDirectedComplete α]
    {C : Set α} {c₀ : α} (hc₀_min : ∀ c ∈ C, c₀ ≤ c)
    (a : ChainClosure C c₀) : c₀ ≤ a.val := by
  rcases a.mem with h0 | ⟨E, hEC, ⟨e, heE⟩, hEa⟩
  · exact h0.ge
  · exact (hc₀_min e (hEC heE)).trans (hEa.1 heE)

private lemma chainClosure_E_S_directedOn {α : Type u} [PartialOrder α]
    [Order.IsDirectedComplete α] {C : Set α} {c₀ : α}
    (hCch : IsChain (· ≤ ·) C) (S : Set (ChainClosure C c₀)) :
    DirectedOn (· ≤ ·) {c ∈ C | ∃ s ∈ S, c ≤ s.val} := by
  rintro c₁ ⟨hc₁C, hs₁⟩ c₂ ⟨hc₂C, hs₂⟩
  rcases eq_or_ne c₁ c₂ with rfl | hne
  · exact ⟨c₁, ⟨hc₁C, hs₁⟩, le_rfl, le_rfl⟩
  · rcases hCch hc₁C hc₂C hne with h₁₂ | h₂₁
    · exact ⟨c₂, ⟨hc₂C, hs₂⟩, h₁₂, le_rfl⟩
    · exact ⟨c₁, ⟨hc₁C, hs₁⟩, le_rfl, h₂₁⟩

private noncomputable def chainClosureCSup {α : Type u} [PartialOrder α]
    [Order.IsDirectedComplete α] {C : Set α} {c₀ : α}
    (hCch : IsChain (· ≤ ·) C)
    (S : Set (ChainClosure C c₀)) : ChainClosure C c₀ :=
  by
    classical
    exact if hE : ({c ∈ C | ∃ s ∈ S, c ≤ s.val}).Nonempty then
      ⟨Classical.choose (Order.IsDirectedComplete.exists_isLUB hE
          (chainClosure_E_S_directedOn hCch S)),
        Or.inr ⟨{c ∈ C | ∃ s ∈ S, c ≤ s.val}, fun _ h ↦ h.1, hE,
          Classical.choose_spec (Order.IsDirectedComplete.exists_isLUB hE
            (chainClosure_E_S_directedOn hCch S))⟩⟩
    else
      ⟨c₀, Or.inl rfl⟩

private lemma chainClosure_isLUB_cSup {α : Type u} [PartialOrder α]
    [Order.IsDirectedComplete α] {C : Set α} {c₀ : α}
    (hCch : IsChain (· ≤ ·) C) (hc₀_min : ∀ c ∈ C, c₀ ≤ c)
    (S : Set (ChainClosure C c₀)) :
    IsLUB S (chainClosureCSup hCch S) := by
  classical
  dsimp [chainClosureCSup]
  split_ifs with hE
  · set hw := Classical.choose_spec
      (Order.IsDirectedComplete.exists_isLUB hE (chainClosure_E_S_directedOn hCch S))
    constructor
    · intro s hsS
      change s.val ≤ _
      rcases s.mem with h0 | ⟨E, hEC, _, hEs⟩
      · obtain ⟨e, heE⟩ := hE
        exact h0.le.trans ((hc₀_min e heE.1).trans (hw.1 heE))
      · exact hEs.2 fun e heE ↦ hw.1 ⟨hEC heE, s, hsS, hEs.1 heE⟩
    · intro b hb
      change _ ≤ b.val
      exact hw.2 fun c ⟨_, s, hsS, hcs⟩ ↦ hcs.trans (hb hsS)
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    constructor
    · intro s hsS
      change s.val ≤ c₀
      rcases s.mem with hsc₀ | ⟨E, hEC, ⟨e, heE⟩, hEs⟩
      · exact hsc₀.le
      · exfalso
        have heES : e ∈ {c ∈ C | ∃ s ∈ S, c ≤ s.val} := ⟨hEC heE, s, hsS, hEs.1 heE⟩
        rw [hE] at heES
        exact heES
    · intro b _
      exact chainClosure_bot_le hc₀_min b

private lemma chainClosureDirectedComplete {α : Type u} [PartialOrder α]
    [Order.IsDirectedComplete α] {C : Set α} {c₀ : α}
    (hCch : IsChain (· ≤ ·) C) (hc₀_min : ∀ c ∈ C, c₀ ≤ c) :
    Order.IsDirectedComplete (ChainClosure C c₀) where
  exists_isLUB D _ _ :=
    ⟨chainClosureCSup hCch D, chainClosure_isLUB_cSup hCch hc₀_min D⟩

/-- For any monotone convergence ($d$-)space $(X, \tau)$, the core compactly generated topology
$\mathcal{C}X$ of $X$ is contained in the Scott topology of $X$ under its specialization order. -/
theorem lemma_scott (X : Type u) [TopologicalSpace X] [T0Space X] [IsDSpace X]
    {U : Set X} (hU : @IsOpen X (TopologicalSpace.coreCompactlyGenerated.{u} X) U) :
    @IsOpen (Specialization X) (Topology.scott (Specialization X) Set.univ)
      (Specialization.ofEquiv ⁻¹' U) := by
  have hDS := isDSpace_iff_isDirectedComplete_and_isOpen_scott.mp ‹IsDSpace X›
  have : Order.IsDirectedComplete (Specialization X) := hDS.1
  let V : Set (Specialization X) := Specialization.ofEquiv ⁻¹' U
  have hup : IsUpperSet V := by
    intro x y hxy hx
    have hspec : Specialization.ofEquiv y ⤳ Specialization.ofEquiv x := by
      have h' : Specialization.toEquiv (Specialization.ofEquiv x) ≤
          Specialization.toEquiv (Specialization.ofEquiv y) := by
        simpa using hxy
      exact h'
    have hspec_ccg :
        @Specializes X (TopologicalSpace.coreCompactlyGenerated.{u} X)
          (Specialization.ofEquiv y) (Specialization.ofEquiv x) :=
      specializes_coreCompactlyGenerated_iff.mpr hspec
    exact (@Specializes.mem_open X (TopologicalSpace.coreCompactlyGenerated.{u} X)
      _ _ U hspec_ccg hU) hx
  refine Topology.IsScott.isOpen_of_wellOrderedChain hup ?_
  intro C hCne hCch hCwf s hClub hsV
  have : Nonempty C := hCne.to_subtype
  let c₀Sub : C := hCwf.min Set.univ Set.univ_nonempty
  let c₀ : Specialization X := c₀Sub.1
  have hc₀C : c₀ ∈ C := c₀Sub.2
  have hc₀_min : ∀ c ∈ C, c₀ ≤ c := by
    intro c hcC
    rcases eq_or_ne c₀ c with rfl | hne
    · exact le_rfl
    · rcases hCch hc₀C hcC hne with hle | hgt
      · exact hle
      · exact False.elim (hCwf.not_lt_min Set.univ (Set.mem_univ (⟨c, hcC⟩ : C))
          (lt_of_le_of_ne hgt hne.symm))
  let instDC : Order.IsDirectedComplete (ChainClosure C c₀) :=
    chainClosureDirectedComplete hCch hc₀_min
  let instUCCG : UCoreCompactlyGeneratedSpace.{u} (WithScott (ChainClosure C c₀)) :=
    @WithScott.instUCoreCompactlyGeneratedSpace _ _ instDC _
  let ι : WithScott (ChainClosure C c₀) → X :=
    fun p ↦ Specialization.ofEquiv (WithScott.ofScott p).val
  have isOpen_scott_univ_iff : ∀ {α : Type u} [Preorder α] {S : Set α},
      @IsOpen α (Topology.scott α Set.univ) S ↔ IsUpperSet S ∧ DirSupInaccOn Set.univ S := by
    intro α _ S
    let : TopologicalSpace α := Topology.scott α Set.univ
    have : Topology.IsScott α Set.univ := ⟨rfl⟩
    exact Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
  have hι_cont : Continuous ι := by
    rw [continuous_def]
    intro W hW
    have hW_props := isOpen_scott_univ_iff.mp (hDS.2 W hW)
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
    refine ⟨?_, ?_⟩
    · intro p q hpq hp
      exact hW_props.1 hpq hp
    · intro D _ hDne hDdir p hDlub hp
      let fval : WithScott (ChainClosure C c₀) → Specialization X :=
        fun q ↦ (WithScott.ofScott q).val
      have hD'_ne : (fval '' D).Nonempty := hDne.image _
      have hD'_dir : DirectedOn (· ≤ ·) (fval '' D) := by
        rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
        obtain ⟨q₃, hq₃, h₁₃, h₂₃⟩ := hDdir q₁ hq₁ q₂ hq₂
        exact ⟨_, ⟨q₃, hq₃, rfl⟩, h₁₃, h₂₃⟩
      have hD'_lub : IsLUB (fval '' D) (fval p) := by
        constructor
        · rintro _ ⟨q, hq, rfl⟩
          exact hDlub.1 hq
        · intro y hy
          have hsub :
              {c ∈ C | ∃ q ∈ WithScott.ofScott '' D, c ≤ q.val} ⊆ Set.Iic y := by
            rintro c ⟨_, ⟨q, ⟨d, hd, rfl⟩, hcq⟩⟩
            exact hcq.trans (hy ⟨d, hd, rfl⟩)
          have hD_of : IsLUB (WithScott.ofScott '' D) (WithScott.ofScott p) :=
            ⟨fun _ ⟨q, hq, hq_eq⟩ ↦ hq_eq ▸ hDlub.1 hq,
              fun b hb ↦ hDlub.2 fun q hq ↦ hb (Set.mem_image_of_mem WithScott.ofScott hq)⟩
          have hsup_eq : WithScott.ofScott p =
              chainClosureCSup hCch (WithScott.ofScott '' D) :=
            hD_of.unique (chainClosure_isLUB_cSup hCch hc₀_min (WithScott.ofScott '' D))
          change (WithScott.ofScott p).val ≤ y
          rw [hsup_eq]
          dsimp [chainClosureCSup]
          split_ifs with hE
          · exact (Classical.choose_spec
              (Order.IsDirectedComplete.exists_isLUB hE
                (chainClosure_E_S_directedOn hCch _))).2 hsub
          · obtain ⟨q₀, hq₀⟩ := hDne
            exact (chainClosure_bot_le hc₀_min (WithScott.ofScott q₀)).trans
              (hy ⟨q₀, hq₀, rfl⟩)
      obtain ⟨_, ⟨q, hq, rfl⟩, hqW⟩ := hW_props.2 (Set.mem_univ _) hD'_ne hD'_dir hD'_lub hp
      exact ⟨q, hq, hqW⟩
  have hpre_open : IsOpen (ι ⁻¹' U) := by
    have hccg : @IsOpen (WithScott (ChainClosure C c₀))
        (TopologicalSpace.coreCompactlyGenerated.{u} (WithScott (ChainClosure C c₀)))
        (ι ⁻¹' U) := by
      rw [isOpen_coreCompactlyGenerated_iff]
      intro K _ _ f hf
      have hcomp : Continuous (ι ∘ f) := hι_cont.comp hf
      rw [isOpen_coreCompactlyGenerated_iff] at hU
      exact hU K (ι ∘ f) hcomp
    exact @UCoreCompactlyGeneratedSpace.isOpen _ _ instUCCG (ι ⁻¹' U) fun K f ↦
      (isOpen_coreCompactlyGenerated_iff.mp hccg) K f f.continuous
  have hpre_props :=
    (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hpre_open
  let C_lift : Set (WithScott (ChainClosure C c₀)) :=
    {p | (WithScott.ofScott p).val ∈ C}
  have hCl_ne : C_lift.Nonempty := ⟨WithScott.toScott ⟨c₀, Or.inl rfl⟩, hc₀C⟩
  have hCl_dir : DirectedOn (· ≤ ·) C_lift := by
    intro p₁ hp₁ p₂ hp₂
    rcases eq_or_ne (WithScott.ofScott p₁).val (WithScott.ofScott p₂).val with heq | hne
    · exact ⟨p₁, hp₁, le_rfl, heq.symm.le⟩
    · rcases hCch hp₁ hp₂ hne with h₁₂ | h₂₁
      · exact ⟨p₂, hp₂, h₁₂, le_rfl⟩
      · exact ⟨p₁, hp₁, le_rfl, h₂₁⟩
  let s_lift : WithScott (ChainClosure C c₀) :=
    WithScott.toScott ⟨s, Or.inr ⟨C, Set.Subset.rfl, hCne, hClub⟩⟩
  have hCl_lub : IsLUB C_lift s_lift := by
    constructor
    · intro p hp
      exact hClub.1 hp
    · intro b hb
      exact hClub.2 fun c hcC ↦
        @hb (WithScott.toScott ⟨c, Or.inr ⟨{c}, Set.singleton_subset_iff.mpr hcC,
          Set.singleton_nonempty c, isLUB_singleton⟩⟩) hcC
  obtain ⟨p, hpC, hpU⟩ := hpre_props.2 (Set.mem_univ _) hCl_ne hCl_dir hCl_lub hsV
  exact ⟨(WithScott.ofScott p).val, hpC, hpU⟩

end TransfiniteAndScott

section StandardSobrificationCore

universe u

/-- The standard sobrification $X^s = \{A \subseteq X \mid A \in \mathbf{IRR}(X)\}$ of a $T_0$
space $X$, topologized by $U^s = \{A \in X^s \mid A \cap U \neq \emptyset\}$ for open
$U \subseteq X$. -/
abbrev StandardSobrification (X : Type u) [TopologicalSpace X] [T0Space X] : Type u :=
  SubsetSelection.irreducible.{u}.Completion X

/-- The canonical sobrification unit $\eta_X^s : X \to X^s$, $x \mapsto \mathrm{cl}(\{x\})$. -/
def standardSobrificationUnit (X : Type u) [TopologicalSpace X] [T0Space X] :
    X → StandardSobrification X :=
  SubsetSelection.Completion.unit SubsetSelection.irreducible.{u}

/-- Unfolding equation for `standardSobrificationUnit`. -/
theorem standardSobrificationUnit_def (X : Type u) [TopologicalSpace X] [T0Space X] :
    standardSobrificationUnit X =
      SubsetSelection.Completion.unit SubsetSelection.irreducible.{u} := by
  rfl

@[simp]
theorem standardSobrificationUnit_carrier {X : Type u} [TopologicalSpace X] [T0Space X] (x : X) :
    (standardSobrificationUnit X x).carrier = closure ({x} : Set X) :=
  SubsetSelection.Completion.unit_carrier SubsetSelection.irreducible.{u} x

/-- Specialization order on `StandardSobrification X` coincides with inclusion of carriers. -/
theorem specialization_le_standardSobrification_iff {X : Type u} [TopologicalSpace X] [T0Space X]
    {A B : StandardSobrification X} :
    Specialization.toEquiv A ≤ Specialization.toEquiv B ↔ A.carrier ⊆ B.carrier := by
  change B ⤳ A ↔ A.carrier ⊆ B.carrier
  rw [specializes_iff_mem_closure, SubsetSelection.Completion.closure_singleton_eq_subset]
  rfl

private lemma completion_ext {H : SubsetSelection.{u}} {X : Type u} [TopologicalSpace X]
    [T0Space X] {A B : H.Completion X} (h : A.carrier = B.carrier) : A = B := by
  cases A; cases B
  simp only [SubsetSelection.Completion.mk.injEq]
  exact h

/-- For any poset $P$ whose Scott space $\Sigma P$ is well-filtered (hence a dcpo) and not sober,
if every irreducible closed subset of $\Sigma P$ is either $\downarrow x$ ($x \in P$) or $P$,
then the core compactly generated topology of the standard sobrification $P^s$ of $\Sigma P$
coincides with the Scott topology under its specialization order $(\mathbf{IRR}(\Sigma P),
\subseteq)$. -/
theorem proposition_core {P : Type u} [PartialOrder P]
    [IsWellFilteredSpace (WithScott P)]
    (hnot_sober : ¬ QuasiSober (WithScott P))
    (hirr : ∀ A : Set (WithScott P), IsIrreducible A → IsClosed A →
      (∃ x : P, A = Set.Iic (WithScott.toScott x)) ∨ A = Set.univ) :
    ∀ 𝒰 : Set (StandardSobrification (WithScott P)),
      @IsOpen (StandardSobrification (WithScott P))
          (TopologicalSpace.coreCompactlyGenerated.{u} (StandardSobrification (WithScott P))) 𝒰 ↔
        @IsOpen (Specialization (StandardSobrification (WithScott P)))
          (Topology.scott (Specialization (StandardSobrification (WithScott P))) Set.univ)
          (Specialization.ofEquiv ⁻¹' 𝒰) := by
  let X := WithScott P
  let Ps := StandardSobrification X
  have : QuasiSober Ps := by
    rw [← SubsetSelection.isHSober_irreducible_iff_quasiSober]
    exact SubsetSelection.isHSober_completion SubsetSelection.irreducible.{u}
      SubsetSelection.isIrreducible_irreducible X
  have : IsWellFilteredSpace Ps := IsWellFilteredSpace.of_quasiSober
  have : IsDSpace Ps := IsDSpace.of_isWellFilteredSpace
  have huniv_irr : IsIrreducible (Set.univ : Set X) := by
    by_contra hnot
    apply hnot_sober
    refine ⟨fun {A} hA hAcl ↦ ?_⟩
    rcases hirr A hA hAcl with ⟨x, rfl⟩ | rfl
    · exact ⟨WithScott.toScott x, Topology.IsScott.closure_singleton⟩
    · exact False.elim (hnot hA)
  let topPs : Ps :=
    ⟨Set.univ, isClosed_univ,
      SubsetSelection.IsHDetermined.of_mem_sets
        ((SubsetSelection.mem_irreducible_sets_iff).mpr huniv_irr)⟩
  have hspec_iff : ∀ A B : Ps, A ⤳ B ↔ B.carrier ⊆ A.carrier := by
    intro A B
    rw [specializes_iff_mem_closure, SubsetSelection.Completion.closure_singleton_eq_subset]
    rfl
  have htop_spec : ∀ A : Ps, topPs ⤳ A := fun A ↦ (hspec_iff topPs A).mpr (Set.subset_univ _)
  have hle_top : ∀ A : Ps, Specialization.toEquiv A ≤ Specialization.toEquiv topPs :=
    fun A ↦ htop_spec A
  let η : X → Ps := standardSobrificationUnit X
  have hemb : Topology.IsEmbedding η :=
    SubsetSelection.Completion.isEmbedding_unit SubsetSelection.irreducible.{u}
  have hη_carrier : ∀ x : X, (η x).carrier = Set.Iic x := by
    intro x
    rw [standardSobrificationUnit_carrier, Topology.IsScott.closure_singleton]
  have hη_ne_top : ∀ x : X, η x ≠ topPs := by
    intro x hx
    apply hnot_sober
    refine ⟨fun {A} hA hAcl ↦ ?_⟩
    rcases hirr A hA hAcl with ⟨y, rfl⟩ | rfl
    · exact ⟨WithScott.toScott y, Topology.IsScott.closure_singleton⟩
    · refine ⟨x, ?_⟩
      change closure ({x} : Set X) = Set.univ
      rw [Topology.IsScott.closure_singleton, ← hη_carrier x, hx]
  have hη_surj_compl : ∀ A : Ps, A ≠ topPs → ∃ x : X, η x = A := by
    intro A hA
    have hAirr : IsIrreducible A.carrier :=
      (SubsetSelection.mem_irreducible_sets_iff).mp
        (SubsetSelection.IsHDetermined.isIrreducible SubsetSelection.isIrreducible_irreducible
          A.isHDetermined)
    rcases hirr A.carrier hAirr A.isClosed with ⟨x, hx⟩ | huniv
    · refine ⟨WithScott.toScott x, completion_ext ?_⟩
      rw [hη_carrier, hx]
    · exact False.elim (hA (completion_ext huniv))
  have htop_open :
      @IsOpen Ps (TopologicalSpace.coreCompactlyGenerated.{u} Ps) ({topPs} : Set Ps) := by
    rw [isOpen_coreCompactlyGenerated_iff_locallyCompactSober]
    intro C _ _ _ _ ρ hρ
    have : IsWellFilteredSpace C := IsWellFilteredSpace.of_quasiSober
    rw [isOpen_iff_mem_nhds]
    intro c hc
    have hρc : ρ c = topPs := hc
    let ℛ : Set (Set C) := {K : Set C | IsCompactSaturated K ∧ c ∈ interior K}
    have hℛ_ne : ℛ.Nonempty := by
      obtain ⟨K, hKc, hcK⟩ := exists_compact_mem_nhds c
      refine ⟨nhdsKer K, ?_, ?_⟩
      · exact ⟨hKc.nhdsKer, PaperLib.TopologicalSpace.stableUnderGeneralization_nhdsKer K⟩
      · rw [mem_interior_iff_mem_nhds]
        exact Filter.mem_of_superset hcK subset_nhdsKer
    have hℛ_filt : IsFilteredFamily ℛ := by
      refine ⟨hℛ_ne, ?_⟩
      intro K₁ ⟨hK₁, hc₁⟩ K₂ ⟨hK₂, hc₂⟩
      have hnhds : K₁ ∩ K₂ ∈ 𝓝 c :=
        Filter.inter_mem (mem_interior_iff_mem_nhds.mp hc₁) (mem_interior_iff_mem_nhds.mp hc₂)
      obtain ⟨K₃, ⟨hcK₃, hK₃c⟩, hK₃sub⟩ := (compact_basis_nhds c).mem_iff.mp hnhds
      refine ⟨nhdsKer K₃,
        ⟨⟨hK₃c.nhdsKer, PaperLib.TopologicalSpace.stableUnderGeneralization_nhdsKer K₃⟩, ?_⟩,
        ?_, ?_⟩
      · rw [mem_interior_iff_mem_nhds]
        exact Filter.mem_of_superset hcK₃ subset_nhdsKer
      · exact (nhdsKer_mono (hK₃sub.trans Set.inter_subset_left)).trans
          (PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_eq hK₁.2).subset
      · exact (nhdsKer_mono (hK₃sub.trans Set.inter_subset_right)).trans
          (PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_eq hK₂.2).subset
    have hsInter_K : ⋂₀ ℛ = nhdsKer ({c} : Set C) :=
      (nhdsKer_eq_sInter_interior_isCompactSaturated c).symm
    have hsInter_img : (⋂ K ∈ ℛ, nhdsKer (ρ '' K)) = ({topPs} : Set Ps) := by
      have h81 := sInter_nhdsKer_image_of_isWellFilteredSpace hρ hℛ_filt (fun _ hK ↦ hK.1)
      rw [hsInter_K] at h81
      have himg_eq : nhdsKer (ρ '' nhdsKer ({c} : Set C)) = ({topPs} : Set Ps) := by
        ext B
        simp only [Set.mem_singleton_iff]
        constructor
        · intro hB
          have hBtop : B ⤳ topPs := by
            rw [specializes_iff_forall_open]
            intro U hU htopU
            have hopen_pre : IsOpen (ρ ⁻¹' U) := hU.preimage hρ
            have hc_pre : c ∈ ρ ⁻¹' U := by
              change ρ c ∈ U
              rw [hρc]
              exact htopU
            have hker_sub : nhdsKer ({c} : Set C) ⊆ ρ ⁻¹' U := fun y hy ↦
              mem_nhdsKer.mp hy (ρ ⁻¹' U) hopen_pre (Set.singleton_subset_iff.mpr hc_pre)
            have himg_sub : ρ '' nhdsKer ({c} : Set C) ⊆ U := Set.image_subset_iff.mpr hker_sub
            exact mem_nhdsKer.mp hB U hU himg_sub
          exact completion_ext
            (Set.Subset.antisymm (Set.subset_univ _) ((hspec_iff B topPs).mp hBtop))
        · rintro rfl
          exact subset_nhdsKer ⟨c, subset_nhdsKer (Set.mem_singleton c), hρc⟩
      rw [himg_eq] at h81
      exact h81
    let ℱ : Set (Set X) := (fun K : Set C ↦ η ⁻¹' nhdsKer (ρ '' K)) '' ℛ
    have hℱ_filt : IsFilteredFamily ℱ := by
      refine ⟨?_, ?_⟩
      · obtain ⟨K₀, hK₀⟩ := hℛ_ne
        exact ⟨_, K₀, hK₀, rfl⟩
      · rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
        obtain ⟨K₃, hK₃, h₃₁, h₃₂⟩ := hℛ_filt.directedOn K₁ hK₁ K₂ hK₂
        refine ⟨_, ⟨K₃, hK₃, rfl⟩, ?_, ?_⟩
        · exact Set.preimage_mono (nhdsKer_mono (Set.image_mono h₃₁))
        · exact Set.preimage_mono (nhdsKer_mono (Set.image_mono h₃₂))
    have hℱ_cs : ∀ S ∈ ℱ, IsCompactSaturated S := by
      rintro _ ⟨K, hK, rfl⟩
      have hK_img : IsCompactSaturated (nhdsKer (ρ '' K)) :=
        ⟨(hK.1.isCompact.image hρ).nhdsKer,
          PaperLib.TopologicalSpace.stableUnderGeneralization_nhdsKer _⟩
      refine ⟨?_, ?_⟩
      · rw [hemb.isInducing.isCompact_iff]
        have himg_eq : η '' (η ⁻¹' nhdsKer (ρ '' K)) = nhdsKer (ρ '' K) \ {topPs} := by
          ext A
          simp only [Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨hx, hη_ne_top x⟩
          · rintro ⟨hA, hAne⟩
            obtain ⟨x, rfl⟩ := hη_surj_compl A hAne
            exact ⟨x, hA, rfl⟩
        rw [himg_eq, isCompact_iff_finite_subcover]
        intro ι U hUopen hUcov
        by_cases hemp : (nhdsKer (ρ '' K) \ {topPs}).Nonempty
        · obtain ⟨A₀, hA₀⟩ := hemp
          obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hUcov hA₀)
          have htop_mem : topPs ∈ U i₀ := (htop_spec A₀).mem_open (hUopen i₀) hi₀
          have hcov_all : nhdsKer (ρ '' K) ⊆ ⋃ i, U i := by
            intro A hA
            by_cases hAtop : A = topPs
            · subst hAtop
              exact Set.mem_iUnion.mpr ⟨i₀, htop_mem⟩
            · exact hUcov ⟨hA, hAtop⟩
          obtain ⟨t, ht⟩ := (isCompact_iff_finite_subcover.mp hK_img.isCompact) U hUopen hcov_all
          exact ⟨t, fun A hA ↦ ht hA.1⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp]
          exact ⟨∅, Set.empty_subset _⟩
      · intro x y hxy hx
        have hspec : η y ⤳ η x := hxy.map hemb.continuous
        exact PaperLib.TopologicalSpace.stableUnderGeneralization_nhdsKer (ρ '' K) hspec hx
    have hℱ_sInter : ⋂₀ ℱ = ∅ := by
      ext x
      simp only [Set.mem_sInter, Set.mem_empty_iff_false, iff_false]
      intro hall
      have hmem : η x ∈ ⋂ K ∈ ℛ, nhdsKer (ρ '' K) :=
        Set.mem_iInter₂.mpr fun K hK ↦ hall _ ⟨K, hK, rfl⟩
      rw [hsInter_img, Set.mem_singleton_iff] at hmem
      exact hη_ne_top x hmem
    obtain ⟨_, ⟨K, hK, rfl⟩, hKsub⟩ :=
      (isWellFilteredSpace_iff X).mp ‹IsWellFilteredSpace X› hℱ_filt hℱ_cs isOpen_empty
        hℱ_sInter.subset
    refine Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hK.2) ?_
    intro y hy
    change ρ y = topPs
    by_contra hne
    obtain ⟨x, hx⟩ := hη_surj_compl (ρ y) hne
    have hρy_mem : ρ y ∈ nhdsKer (ρ '' K) := subset_nhdsKer (Set.mem_image_of_mem ρ hy)
    rw [← hx] at hρy_mem
    exact hKsub hρy_mem
  intro 𝒰
  constructor
  · exact lemma_scott Ps
  · intro h𝒰
    have h𝒰_props : IsUpperSet (Specialization.ofEquiv ⁻¹' 𝒰) ∧
        DirSupInaccOn Set.univ (Specialization.ofEquiv ⁻¹' 𝒰) := by
      let : TopologicalSpace (Specialization Ps) := Topology.scott (Specialization Ps) Set.univ
      have : Topology.IsScott (Specialization Ps) Set.univ := ⟨rfl⟩
      exact Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn.mp h𝒰
    by_cases hemp : 𝒰 = ∅
    · subst hemp
      exact @isOpen_empty Ps (TopologicalSpace.coreCompactlyGenerated.{u} Ps)
    · have h𝒰ne : 𝒰.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
      have htop_in : topPs ∈ 𝒰 := by
        obtain ⟨A₀, hA₀⟩ := h𝒰ne
        exact h𝒰_props.1 (hle_top A₀) hA₀
      let U : Set P := {x : P | η (WithScott.toScott x) ∈ 𝒰}
      let U' : Set X := (WithScott.toScott : P → X) ⁻¹' U
      have hU_open : IsOpen U' := by
        rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
        refine ⟨?_, ?_⟩
        · intro x y hxy hx
          have hle : Specialization.toEquiv (η (WithScott.toScott x)) ≤
              Specialization.toEquiv (η (WithScott.toScott y)) := by
            change η (WithScott.toScott y) ⤳ η (WithScott.toScott x)
            rw [hspec_iff, hη_carrier, hη_carrier]
            exact Set.Iic_subset_Iic.mpr hxy
          exact h𝒰_props.1 hle hx
        · intro D _ hDne hDdir x hDlub hx
          let 𝒟 : Set (Specialization Ps) :=
            (fun d : WithScott P ↦ Specialization.toEquiv (η d)) '' D
          have h𝒟_ne : 𝒟.Nonempty := hDne.image _
          have h𝒟_dir : DirectedOn (· ≤ ·) 𝒟 := by
            rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
            obtain ⟨d₃, hd₃, h₁₃, h₂₃⟩ := hDdir d₁ hd₁ d₂ hd₂
            refine ⟨_, ⟨d₃, hd₃, rfl⟩, ?_, ?_⟩
            · change η d₃ ⤳ η d₁
              rw [hspec_iff, hη_carrier, hη_carrier]
              exact Set.Iic_subset_Iic.mpr h₁₃
            · change η d₃ ⤳ η d₂
              rw [hspec_iff, hη_carrier, hη_carrier]
              exact Set.Iic_subset_Iic.mpr h₂₃
          have h𝒟_lub : IsLUB 𝒟 (Specialization.toEquiv (η x)) := by
            constructor
            · rintro _ ⟨d, hd, rfl⟩
              change η x ⤳ η d
              rw [hspec_iff, hη_carrier, hη_carrier]
              exact Set.Iic_subset_Iic.mpr (hDlub.1 hd)
            · intro B hB
              change Specialization.ofEquiv B ⤳ η x
              rw [hspec_iff, hη_carrier]
              have hDsubB : D ⊆ (Specialization.ofEquiv B).carrier := by
                intro d hd
                have hdB : (η d).carrier ⊆ (Specialization.ofEquiv B).carrier :=
                  (hspec_iff _ _).mp (hB ⟨d, hd, rfl⟩)
                rw [hη_carrier] at hdB
                exact hdB le_rfl
              have hxB : x ∈ (Specialization.ofEquiv B).carrier := by
                by_contra hxBc
                have hcompl_open : IsOpen ((Specialization.ofEquiv B).carrierᶜ) :=
                  (Specialization.ofEquiv B).isClosed.isOpen_compl
                have hB_props :=
                  (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
                    (D := Set.univ)).mp hcompl_open
                obtain ⟨e, heE, heBc⟩ := hB_props.2 (Set.mem_univ _) hDne hDdir hDlub hxBc
                exact heBc (hDsubB heE)
              intro y hy
              have hyx : x ⤳ y := by
                rw [@specializes_iff_mem_closure (WithScott P) _ x y,
                  Topology.IsScott.closure_singleton (α := WithScott P) (a := x)]
                simp only [Set.mem_Iic] at hy ⊢
                exact hy
              exact hyx.mem_closed (Specialization.ofEquiv B).isClosed hxB
          obtain ⟨_, ⟨d, hd, hd_eq⟩, hd𝒰⟩ := h𝒰_props.2 (Set.mem_univ _) h𝒟_ne h𝒟_dir h𝒟_lub hx
          dsimp only at hd_eq
          rw [← hd_eq] at hd𝒰
          exact ⟨d, hd, hd𝒰⟩
      have h𝒰_eq :
          𝒰 = SubsetSelection.Completion.diamond (X := X) SubsetSelection.irreducible.{u} U' ∪
            {topPs} := by
        ext A
        simp only [Set.mem_union, SubsetSelection.Completion.mem_diamond_iff,
          Set.mem_singleton_iff]
        constructor
        · intro hA
          by_cases hAtop : A = topPs
          · exact Or.inr hAtop
          · left
            obtain ⟨x, rfl⟩ := hη_surj_compl A hAtop
            refine ⟨x, ?_, hA⟩
            rw [hη_carrier]
            exact le_rfl
        · rintro (⟨x, hxA, hxU⟩ | rfl)
          · have hle : Specialization.toEquiv (η x) ≤ Specialization.toEquiv A := by
              change A ⤳ η x
              rw [hspec_iff, hη_carrier]
              intro y hy
              have hyx : x ⤳ y := by
                rw [@specializes_iff_mem_closure (WithScott P) _ x y,
                  Topology.IsScott.closure_singleton (α := WithScott P) (a := x)]
                simp only [Set.mem_Iic] at hy ⊢
                exact hy
              exact hyx.mem_closed A.isClosed hxA
            exact h𝒰_props.1 hle hxU
          · exact htop_in
      rw [h𝒰_eq]
      have hdiam_open :
          @IsOpen Ps (TopologicalSpace.coreCompactlyGenerated.{u} Ps)
            (SubsetSelection.Completion.diamond (X := X) SubsetSelection.irreducible.{u} U') :=
        TopologicalSpace.coreCompactlyGenerated_le Ps _
          (SubsetSelection.Completion.isOpen_diamond hU_open)
      exact @IsOpen.union Ps _ _ (TopologicalSpace.coreCompactlyGenerated.{u} Ps)
        hdiam_open htop_open

end StandardSobrificationCore

end

end Papers.arxiv_2305_00372
