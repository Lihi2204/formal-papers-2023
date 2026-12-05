module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02213.GameUltraproduct
public import Papers.arxiv_2301_02213.FrameGames

import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.PrimeSeparator

/-!
# Canonical Extensions and Frame-Game Equivalence

Equivalence between the $\omega$-round frame game $G(\mathcal{F}(\mathcal{A}))$ on the
prime-filter relevance frame and the $\omega$-round representation game $\Gamma_\omega(\mathcal{A})$
(`existsWinsFrameGame_primeFilterFrame_iff_existsWinsRepGame`, Proposition 11), the identity
$\mathsf{wkRA}_\omega = \mathsf{RwkRA}$ (`inWkRA_top_iff_isSubdirectWeakeningRep`), and
representability invariance under canonical extensions
(`isSubdirectWeakeningRep_canonicalExtension_iff`, Proposition 10). All proofs use only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `existsWinsFrameGame_primeFilterFrame_iff_existsWinsRepGame`: Proposition 11 (`main.tex:467-469`),
  proving $\exists$ wins $G(\mathcal{F}(\mathcal{A})) \iff \exists$ wins
  $\Gamma_\omega(\mathcal{A})$.
- `inWkRA_top_iff_isSubdirectWeakeningRep`, `IsRepresentable.inWkRA_top`: equivalence
  $\mathsf{wkRA}_\omega = \mathsf{RwkRA}$ (`main.tex:496`).
- `isSubdirectWeakeningRep_canonicalExtension_iff`: Proposition 10 (`main.tex:440-442`), proving
  that the canonical extension `LowerSet (PrimeFilterCarrier A)` belongs to $\mathsf{RwkRA}$ if and
  only if $\mathcal{A}$ belongs to $\mathsf{RwkRA}$.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 3:
- `main.tex:440-446`: `isSubdirectWeakeningRep_canonicalExtension_iff` (Proposition 10).
- `main.tex:467-475`: `existsWinsFrameGame_primeFilterFrame_iff_existsWinsRepGame`
  (Proposition 11).
- `main.tex:496`: `inWkRA_top_iff_isSubdirectWeakeningRep`, `IsRepresentable.inWkRA_top`.
-/

public section

universe u

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma

/-! ### Prime-Filter Separation and Frame-to-Algebra Networks -/

section FrameToAlgebraGame

private theorem exists_primeFilter_mem_notMem {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A] {s t : A} (hst : ¬(s ≤ t)) :
    ∃ U : PrimeFilterCarrier A, s ∈ U ∧ t ∉ U := by
  have hdisj :
      Disjoint (Order.PFilter.principal s : Set A) (Order.Ideal.principal t : Set A) := by
    rw [Set.disjoint_left]
    intro z hzs hzt
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hzs
    rw [SetLike.mem_coe, Order.Ideal.mem_principal] at hzt
    exact hst (hzs.trans hzt)
  obtain ⟨J, hJprime, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
  let pair := hJprime.toPrimePair
  refine ⟨⟨pair.F, pair.F_isPrime⟩, ?_, ?_⟩
  · have hs : s ∈ pair.F := by
      rw [← SetLike.mem_coe, ← pair.compl_I_eq_F, Set.mem_compl_iff]
      exact Set.disjoint_left.mp hFJ (Order.PFilter.mem_principal.mpr le_rfl)
    exact hs
  · exact Set.disjoint_right.mp (pair.disjoint.symm.mono_right hIJ)
      Order.Ideal.mem_principal_self

private theorem exists_primeFilter_mul_split {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A] {U : PrimeFilterCarrier A} {a b : A}
    (hab : a * b ∈ U) :
    ∃ V W : PrimeFilterCarrier A, a ∈ V ∧ b ∈ W ∧ (primeFilterFrame A).R U V W := by
  have hmem : U ∈ canonicalExtensionHom A (a * b) :=
    (mem_canonicalExtensionHom (a * b) U).mpr hab
  rw [(canonicalExtensionHom A).map_mul a b] at hmem
  obtain ⟨V, haV, W, hbW, hR⟩ := (mem_relevanceFrameMul (primeFilterFrame A) _ _ _).mp hmem
  exact ⟨V, W, (mem_canonicalExtensionHom a V).mp haV,
    (mem_canonicalExtensionHom b W).mp hbW, hR⟩

private abbrev frameNetworkToAlgNetwork {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : FrameNetwork (primeFilterFrame A)) (hCons : M.IsConsistent) : Network A where
  nodes := M.nodes
  label x y := (M.label x y : Set A)
  one_mem x := hCons.diag_I x
  top_mem x y := (M.label x y).top_mem

private theorem frameNetworkToAlgNetwork_isConsistent {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : FrameNetwork (primeFilterFrame A)) (hCons : M.IsConsistent) :
    (frameNetworkToAlgNetwork M hCons).IsConsistent := by
  rw [Network.isConsistent_iff]
  intro x y a ha hna
  have hsymm : a ∈ (primeFilterFrame A).hat (M.label y x) := by
    rw [← hCons.label_symm x y]
    exact ha
  exact ((PrimeFilterCarrier.mem_hat (M.label y x) a).mp hsymm) hna

private def frameNetworkHomToAlgHom {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    {M M' : FrameNetwork (primeFilterFrame A)}
    (hCons : M.IsConsistent) (hCons' : M'.IsConsistent)
    (f : FrameNetwork.PrenetworkHom M M') :
    Network.PrenetworkHom
      (frameNetworkToAlgNetwork M hCons) (frameNetworkToAlgNetwork M' hCons') where
  toFun := f.toFun
  injective := f.injective
  map_label x y a ha := by
    change a ∈ M'.label (f x) (f y)
    rw [← f.map_label x y]
    exact ha

private theorem existsWinsFrameGame_primeFilterFrame_imp_existsWinsRepGame
    (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A]
    (hWin : ExistsWinsFrameGame (primeFilterFrame A) ⊤) :
    ExistsWinsRepGame A ⊤ := by
  rw [existsWinsRepGame_iff]
  rw [existsWinsFrameGame_top_iff] at hWin
  intro a b hab
  obtain ⟨U₀, haU₀, hbU₀⟩ := exists_primeFilter_mem_notMem hab
  obtain ⟨M₀, x₀, y₀, hM₀_lbl, hWin₀⟩ := hWin U₀
  rw [existsWinsFrameGameInf_iff] at hWin₀
  obtain ⟨P_F, hP₀, hStepF⟩ := hWin₀
  have hStepF' : ∀ M, P_F M →
      M.IsConsistent ∧
        ∀ (x y : M.nodes) (a b : PrimeFilterCarrier A),
          (primeFilterFrame A).RMin (M.label x y) a b →
          ∃ (M' : FrameNetwork (primeFilterFrame A))
            (f : FrameNetwork.PrenetworkHom M M') (z : M'.nodes),
            M'.label (f x) z = a ∧ M'.label z (f y) = b ∧ P_F M' :=
    fun M hPM ↦ (FrameGameStep_iff _ _ _).mp (hStepF M hPM)
  have hCons₀ : M₀.IsConsistent := (hStepF' M₀ hP₀).1
  let N₀ := frameNetworkToAlgNetwork M₀ hCons₀
  have haN₀ : a ∈ N₀.label x₀ y₀ := by
    change a ∈ M₀.label x₀ y₀
    rw [hM₀_lbl]
    exact haU₀
  have hnbN₀ : ~b ∈ N₀.label y₀ x₀ := by
    change ~b ∈ M₀.label y₀ x₀
    rw [hCons₀.label_symm y₀ x₀, hM₀_lbl]
    change ~b ∈ PrimeFilterCarrier.hat U₀
    rw [PrimeFilterCarrier.mem_hat, tilde_tilde]
    exact hbU₀
  let P_A : Network A → Prop := fun N ↦
    ∃ (M : FrameNetwork (primeFilterFrame A)) (hCons : M.IsConsistent),
      P_F M ∧ N = frameNetworkToAlgNetwork M hCons
  refine ⟨N₀, x₀, y₀, haN₀, hnbN₀, ?_⟩
  rw [existsWinsFrom_top, existsWinsFromInf_iff]
  refine ⟨P_A, ⟨M₀, hCons₀, hP₀, rfl⟩, ?_⟩
  rintro N ⟨M, hCons, hPM, rfl⟩
  rw [repGameStep_iff]
  refine ⟨frameNetworkToAlgNetwork_isConsistent M hCons, ?_, ?_, ?_, ?_⟩
  · intro x y c d e hc hle
    have hde : d ⊔ e ∈ M.label x y := (M.label x y).mem_of_le hle hc
    rcases ((M.label x y).sup_mem_iff d e).mp hde with hd | he
    · exact ⟨frameNetworkToAlgNetwork M hCons, Network.PrenetworkHom.id _, Or.inl hd,
        M, hCons, hPM, rfl⟩
    · exact ⟨frameNetworkToAlgNetwork M hCons, Network.PrenetworkHom.id _, Or.inr he,
        M, hCons, hPM, rfl⟩
  · intro x y c d hd
    by_cases hc : c ∈ M.label x y
    · exact ⟨frameNetworkToAlgNetwork M hCons, Network.PrenetworkHom.id _, Or.inl hc,
        M, hCons, hPM, rfl⟩
    · refine ⟨frameNetworkToAlgNetwork M hCons, Network.PrenetworkHom.id _, Or.inr ?_,
        M, hCons, hPM, rfl⟩
      change d ∈ M.label y x
      rw [hd, hCons.label_symm y x]
      change ~c ∈ PrimeFilterCarrier.hat (M.label x y)
      rw [PrimeFilterCarrier.mem_hat, tilde_tilde]
      exact hc
  · intro x y z c d hc hd
    refine ⟨frameNetworkToAlgNetwork M hCons, Network.PrenetworkHom.id _, ?_,
      M, hCons, hPM, rfl⟩
    exact hCons.tri_R x z y c hc d hd
  · intro x y c d e hc heq
    have hde : d * e ∈ M.label x y := heq ▸ hc
    obtain ⟨V, W, hdV, heW, hRVW⟩ := exists_primeFilter_mul_split hde
    obtain ⟨V', W', hV'V, hW'W, hRMin⟩ := primeFilterFrame_exists_rMin hRVW
    obtain ⟨M', f, z, hxz, hzy, hPM'⟩ := (hStepF' M hPM).2 x y V' W' hRMin
    have hCons' : M'.IsConsistent := (hStepF' M' hPM').1
    refine ⟨frameNetworkToAlgNetwork M' hCons',
      frameNetworkHomToAlgHom hCons hCons' f, z, ?_, ?_, M', hCons', hPM', rfl⟩
    · change d ∈ M'.label (f x) z
      rw [hxz]
      exact hV'V hdV
    · change e ∈ M'.label z (f y)
      rw [hzy]
      exact hW'W heW

end FrameToAlgebraGame

/-! ### Relativized Weakening Ultrapowers and Forward Frame-Game Strategy -/

section AlgebraToFrameGame

private structure RelWeakeningModel (A : Type u)
    [CyclicInvolutiveUnitalDLatticeMagma A] : Type (u + 1) where
  Y : Type u
  instPO : PartialOrder Y
  nonempty : Nonempty Y
  E : Set (Y × Y)
  hE_eq : Equivalence (fun x y ↦ (x, y) ∈ E)
  hE_le : posetLeRel Y ⊆ E
  hom : @Hom A (RelWeakeningRel Y E hE_eq hE_le) _
    (@RelWeakeningRel.instCyclicInvolutiveUnitalDLatticeMagma Y instPO E hE_eq hE_le)

private abbrev ultrapowerSetoid (Y : Type u) {ι : Type u} (𝒰 : Ultrafilter ι) :
    Setoid (ι → Y) :=
  (𝒰 : Filter ι).productSetoid (fun _ ↦ Y)

private abbrev ultrapowerY (Y : Type u) {ι : Type u} (𝒰 : Ultrafilter ι) : Type u :=
  Quotient (ultrapowerSetoid Y 𝒰)

@[instance_reducible]
private def ultrapowerPO (Y : Type u) (instPO : PartialOrder Y)
    {ι : Type u} (𝒰 : Ultrafilter ι) : PartialOrder (ultrapowerY Y 𝒰) where
  le := Quotient.lift₂
    (fun x y : ι → Y ↦ ∀ᶠ i in (𝒰 : Filter ι), @LE.le Y instPO.toLE (x i) (y i))
    (fun _ _ _ _ hx hy ↦
      propext ⟨fun h ↦ by filter_upwards [hx, hy, h] with i hxi hyi hi; rwa [← hxi, ← hyi],
               fun h ↦ by filter_upwards [hx, hy, h] with i hxi hyi hi; rwa [hxi, hyi]⟩)
  le_refl := Quotient.ind fun _ ↦ Filter.Eventually.of_forall fun _ ↦ instPO.le_refl _
  le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ by
    change ∀ᶠ i in (𝒰 : Filter ι), _
    filter_upwards [h₁, h₂] with i hi₁ hi₂
    exact instPO.le_trans _ _ _ hi₁ hi₂
  le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ by
    apply Quotient.sound
    change ∀ᶠ i in (𝒰 : Filter ι), _
    filter_upwards [h₁, h₂] with i hi₁ hi₂
    exact instPO.le_antisymm _ _ hi₁ hi₂

private def ultrapowerE {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : RelWeakeningModel A) {ι : Type u} (𝒰 : Ultrafilter ι) :
    Set (ultrapowerY M.Y 𝒰 × ultrapowerY M.Y 𝒰) :=
  {p | Quotient.liftOn₂ p.1 p.2
    (fun x y ↦ ∀ᶠ i in (𝒰 : Filter ι), (x i, y i) ∈ M.E)
    (fun _ _ _ _ hx hy ↦
      propext ⟨fun h ↦ by filter_upwards [hx, hy, h] with i hxi hyi hi; rwa [← hxi, ← hyi],
               fun h ↦ by filter_upwards [hx, hy, h] with i hxi hyi hi; rwa [hxi, hyi]⟩)}

private theorem mem_ultrapowerE_iff {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : RelWeakeningModel A) {ι : Type u} (𝒰 : Ultrafilter ι) (x y : ι → M.Y) :
    (Quotient.mk (ultrapowerSetoid M.Y 𝒰) x, Quotient.mk (ultrapowerSetoid M.Y 𝒰) y) ∈
        ultrapowerE M 𝒰 ↔
      ∀ᶠ i in (𝒰 : Filter ι), (x i, y i) ∈ M.E :=
  Iff.rfl

private theorem ultrapowerE_eq {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : RelWeakeningModel A) {ι : Type u} (𝒰 : Ultrafilter ι) :
    Equivalence (fun x y : ultrapowerY M.Y 𝒰 ↦ (x, y) ∈ ultrapowerE M 𝒰) where
  refl := by
    rintro ⟨x⟩
    exact Filter.Eventually.of_forall fun i ↦ M.hE_eq.refl (x i)
  symm := by
    rintro ⟨x⟩ ⟨y⟩ h
    change ∀ᶠ i in (𝒰 : Filter ι), (y i, x i) ∈ M.E
    filter_upwards [h] with i hi
    exact M.hE_eq.symm hi
  trans := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ h₁ h₂
    change ∀ᶠ i in (𝒰 : Filter ι), (x i, z i) ∈ M.E
    filter_upwards [h₁, h₂] with i hi₁ hi₂
    exact M.hE_eq.trans hi₁ hi₂

private theorem ultrapowerE_le {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : RelWeakeningModel A) {ι : Type u} (𝒰 : Ultrafilter ι) :
    @posetLeRel (ultrapowerY M.Y 𝒰) (ultrapowerPO M.Y M.instPO 𝒰).toPreorder ⊆
      ultrapowerE M 𝒰 := by
  let _ : PartialOrder M.Y := M.instPO
  let _ : PartialOrder (ultrapowerY M.Y 𝒰) := ultrapowerPO M.Y M.instPO 𝒰
  rintro ⟨⟨x⟩, ⟨y⟩⟩ hxy
  rw [mem_posetLeRel] at hxy
  have hxy' : ∀ᶠ i in (𝒰 : Filter ι), x i ≤ y i := hxy
  change ∀ᶠ i in (𝒰 : Filter ι), (x i, y i) ∈ M.E
  filter_upwards [hxy'] with i hi
  exact M.hE_le (mem_posetLeRel.mpr hi)

private def ultrapowerHom {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : RelWeakeningModel A) {ι : Type u} (𝒰 : Ultrafilter ι) :
    @Hom A
      (@RelWeakeningRel (ultrapowerY M.Y 𝒰) (ultrapowerPO M.Y M.instPO 𝒰)
        (ultrapowerE M 𝒰) (ultrapowerE_eq M 𝒰) (ultrapowerE_le M 𝒰)) _
      (@RelWeakeningRel.instCyclicInvolutiveUnitalDLatticeMagma
        (ultrapowerY M.Y 𝒰) (ultrapowerPO M.Y M.instPO 𝒰)
        (ultrapowerE M 𝒰) (ultrapowerE_eq M 𝒰) (ultrapowerE_le M 𝒰)) := by
  classical
  let _ : PartialOrder M.Y := M.instPO
  let instPOUlt := ultrapowerPO M.Y M.instPO 𝒰
  let EUlt := ultrapowerE M 𝒰
  let hEUlt_eq := ultrapowerE_eq M 𝒰
  let hEUlt_le := ultrapowerE_le M 𝒰
  let relOf (a : A) : @RelWeakeningRel (ultrapowerY M.Y 𝒰) instPOUlt EUlt hEUlt_eq hEUlt_le :=
    { carrier := {p | Quotient.liftOn₂ p.1 p.2
        (fun x y ↦ ∀ᶠ i in (𝒰 : Filter ι), (x i, y i) ∈ M.hom a)
        (fun _ _ _ _ hx hy ↦
          propext ⟨fun h ↦ by filter_upwards [hx, hy, h] with i hxi hyi hi; rwa [← hxi, ← hyi],
                   fun h ↦ by filter_upwards [hx, hy, h] with i hxi hyi hi; rwa [hxi, hyi]⟩)}
      isWeakening := by
        rw [@isWeakeningRelation_def (ultrapowerY M.Y 𝒰) instPOUlt]
        rintro ⟨x'⟩ ⟨x⟩ ⟨y⟩ ⟨y'⟩ hx hxy hy
        change ∀ᶠ i in (𝒰 : Filter ι), _
        filter_upwards [hx, hxy, hy] with i h1 h2 h3
        exact (M.hom a).weakening h1 h2 h3
      subset_eqv := by
        rintro ⟨⟨x⟩, ⟨y⟩⟩ hxy
        change ∀ᶠ i in (𝒰 : Filter ι), _
        filter_upwards [hxy] with i hi
        exact (M.hom a).subset_eqv hi }
  have memRel : ∀ {x y : ι → M.Y} {a : A},
      (Quotient.mk (ultrapowerSetoid M.Y 𝒰) x, Quotient.mk (ultrapowerSetoid M.Y 𝒰) y) ∈ relOf a ↔
        ∀ᶠ i in (𝒰 : Filter ι), (x i, y i) ∈ M.hom a :=
    fun {_ _ _} ↦ Iff.rfl
  exact
    { toFun := relOf
      map_inf' := fun a b ↦ by
        ext ⟨⟨x⟩, ⟨y⟩⟩
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_inf]
        change (Quotient.mk _ x, Quotient.mk _ y) ∈ relOf (a ⊓ b) ↔
          (Quotient.mk _ x, Quotient.mk _ y) ∈ relOf a ∧
            (Quotient.mk _ x, Quotient.mk _ y) ∈ relOf b
        simp only [memRel, ← Filter.eventually_and]
        refine Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ ?_)
        rw [M.hom.map_inf, RelWeakeningRel.mem_inf]
      map_sup' := fun a b ↦ by
        ext ⟨⟨x⟩, ⟨y⟩⟩
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_sup]
        change (Quotient.mk _ x, Quotient.mk _ y) ∈ relOf (a ⊔ b) ↔
          (Quotient.mk _ x, Quotient.mk _ y) ∈ relOf a ∨
            (Quotient.mk _ x, Quotient.mk _ y) ∈ relOf b
        simp only [memRel, ← Ultrafilter.eventually_or]
        refine Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ ?_)
        rw [M.hom.map_sup, RelWeakeningRel.mem_sup]
      map_bot' := by
        ext ⟨⟨x⟩, ⟨y⟩⟩
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_bot]
        change (Quotient.mk _ x, Quotient.mk _ y) ∈ relOf ⊥ ↔ False
        simp only [memRel, iff_false]
        intro hbot
        have hfalse : ∀ᶠ _ : ι in (𝒰 : Filter ι), False := by
          filter_upwards [hbot] with i hi
          rw [M.hom.map_bot, RelWeakeningRel.mem_bot] at hi
          exact hi
        exact 𝒰.neBot.ne (Filter.eventually_false_iff_eq_bot.mp hfalse)
      map_top' := by
        ext ⟨⟨x⟩, ⟨y⟩⟩
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_top]
        change (Quotient.mk _ x, Quotient.mk _ y) ∈ relOf ⊤ ↔
          (Quotient.mk _ x, Quotient.mk _ y) ∈ EUlt
        simp only [memRel]
        change (∀ᶠ i in (𝒰 : Filter ι), (x i, y i) ∈ M.hom ⊤) ↔
          ∀ᶠ i in (𝒰 : Filter ι), (x i, y i) ∈ M.E
        refine Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ ?_)
        rw [M.hom.map_top, RelWeakeningRel.mem_top]
      map_mul' := fun a b ↦ by
        ext ⟨⟨x⟩, ⟨y⟩⟩
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_mul]
        change (Quotient.mk _ x, Quotient.mk _ y) ∈ relOf (a * b) ↔
          ∃ z : ultrapowerY M.Y 𝒰,
            (Quotient.mk _ x, z) ∈ relOf a ∧ (z, Quotient.mk _ y) ∈ relOf b
        simp only [memRel]
        refine ⟨fun hab ↦ ?_, fun ⟨z, ha, hb⟩ ↦ ?_⟩
        · have hex : ∀ᶠ i in (𝒰 : Filter ι), ∃ z : M.Y,
              (x i, z) ∈ M.hom a ∧ (z, y i) ∈ M.hom b := by
            filter_upwards [hab] with i hi
            rw [M.hom.map_mul, RelWeakeningRel.mem_mul] at hi
            exact hi
          let zFn : ι → M.Y := fun i ↦
            if h : ∃ z : M.Y, (x i, z) ∈ M.hom a ∧ (z, y i) ∈ M.hom b
            then Classical.choose h else Classical.choice M.nonempty
          refine ⟨Quotient.mk _ zFn, ?_, ?_⟩
          · rw [memRel]
            filter_upwards [hex] with i hi
            simpa only [zFn, dite_eq_left hi] using (Classical.choose_spec hi).1
          · rw [memRel]
            filter_upwards [hex] with i hi
            simpa only [zFn, dite_eq_left hi] using (Classical.choose_spec hi).2
        · obtain ⟨zf⟩ := z
          change (Quotient.mk _ x, Quotient.mk _ zf) ∈ relOf a at ha
          change (Quotient.mk _ zf, Quotient.mk _ y) ∈ relOf b at hb
          rw [memRel] at ha hb
          filter_upwards [ha, hb] with i hia hib
          rw [M.hom.map_mul, RelWeakeningRel.mem_mul]
          exact ⟨zf i, hia, hib⟩
      map_one' := by
        ext ⟨⟨x⟩, ⟨y⟩⟩
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_one]
        change (Quotient.mk _ x, Quotient.mk _ y) ∈ relOf 1 ↔
          @LE.le (ultrapowerY M.Y 𝒰) instPOUlt.toLE (Quotient.mk _ x) (Quotient.mk _ y)
        simp only [memRel]
        change (∀ᶠ i in (𝒰 : Filter ι), (x i, y i) ∈ M.hom 1) ↔
          ∀ᶠ i in (𝒰 : Filter ι), x i ≤ y i
        refine Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ ?_)
        rw [M.hom.map_one, RelWeakeningRel.mem_one]
      map_tilde' := fun a ↦ by
        ext ⟨⟨x⟩, ⟨y⟩⟩
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_tilde]
        change (Quotient.mk _ x, Quotient.mk _ y) ∈ relOf (~a) ↔
          (Quotient.mk _ x, Quotient.mk _ y) ∈ EUlt ∧
            (Quotient.mk _ y, Quotient.mk _ x) ∉ relOf a
        simp only [memRel]
        change (∀ᶠ i in (𝒰 : Filter ι), (x i, y i) ∈ M.hom (~a)) ↔
          (∀ᶠ i in (𝒰 : Filter ι), (x i, y i) ∈ M.E) ∧
            ¬∀ᶠ i in (𝒰 : Filter ι), (y i, x i) ∈ M.hom a
        rw [← Ultrafilter.eventually_not, ← Filter.eventually_and]
        refine Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ ?_)
        rw [M.hom.map_tilde, RelWeakeningRel.mem_tilde] }

private theorem mem_ultrapowerHom_iff {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : RelWeakeningModel A) {ι : Type u} (𝒰 : Ultrafilter ι)
    (x y : ι → M.Y) (a : A) :
    (Quotient.mk (ultrapowerSetoid M.Y 𝒰) x, Quotient.mk (ultrapowerSetoid M.Y 𝒰) y) ∈
        ultrapowerHom M 𝒰 a ↔
      ∀ᶠ i in (𝒰 : Filter ι), (x i, y i) ∈ M.hom a :=
  Iff.rfl

private abbrev RelWeakeningModel.ultrapower {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : RelWeakeningModel A) {ι : Type u} (𝒰 : Ultrafilter ι) : RelWeakeningModel A where
  Y := ultrapowerY M.Y 𝒰
  instPO := ultrapowerPO M.Y M.instPO 𝒰
  nonempty := ⟨Quotient.mk (ultrapowerSetoid M.Y 𝒰) fun _ ↦ Classical.choice M.nonempty⟩
  E := ultrapowerE M 𝒰
  hE_eq := ultrapowerE_eq M 𝒰
  hE_le := ultrapowerE_le M 𝒰
  hom := ultrapowerHom M 𝒰

private def RelWeakeningModel.diag {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : RelWeakeningModel A) {ι : Type u} (𝒰 : Ultrafilter ι) (y : M.Y) :
    ultrapowerY M.Y 𝒰 :=
  Quotient.mk (ultrapowerSetoid M.Y 𝒰) (fun _ ↦ y)

private theorem RelWeakeningModel.diag_mem_E_iff {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : RelWeakeningModel A) {ι : Type u} (𝒰 : Ultrafilter ι) (x y : M.Y) :
    (M.diag 𝒰 x, M.diag 𝒰 y) ∈ ultrapowerE M 𝒰 ↔ (x, y) ∈ M.E := by
  have : Filter.NeBot (𝒰 : Filter ι) := 𝒰.neBot
  rw [RelWeakeningModel.diag, RelWeakeningModel.diag, mem_ultrapowerE_iff]
  exact Filter.eventually_const

private theorem RelWeakeningModel.diag_mem_hom_iff {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : RelWeakeningModel A) {ι : Type u} (𝒰 : Ultrafilter ι) (x y : M.Y) (a : A) :
    (M.diag 𝒰 x, M.diag 𝒰 y) ∈ ultrapowerHom M 𝒰 a ↔ (x, y) ∈ M.hom a := by
  have : Filter.NeBot (𝒰 : Filter ι) := 𝒰.neBot
  rw [RelWeakeningModel.diag, RelWeakeningModel.diag, mem_ultrapowerHom_iff]
  exact Filter.eventually_const

private def RelWeakeningModel.pfOfPair {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : RelWeakeningModel A) {p q : M.Y} (hpq : (p, q) ∈ M.E) :
    PrimeFilterCarrier A :=
  let _ : PartialOrder M.Y := M.instPO
  let F₀ : Order.PFilter A := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {c : A | (p, q) ∈ M.hom c})
      ⟨⊤, by
        change (p, q) ∈ M.hom ⊤
        rw [M.hom.map_top, RelWeakeningRel.mem_top]
        exact hpq⟩
      (fun x hx y hy ↦ ⟨x ⊓ y, by
        change (p, q) ∈ M.hom (x ⊓ y)
        rw [M.hom.map_inf, RelWeakeningRel.mem_inf]
        exact ⟨hx, hy⟩, inf_le_left, inf_le_right⟩)
      (fun {x y} hxy hx ↦ M.hom.monotone hxy hx)
  let I₀ : Order.Ideal A :=
    { carrier := {c : A | (p, q) ∉ M.hom c}
      lower' := fun _ _ hxy hy hx ↦ hy (M.hom.monotone hxy hx)
      nonempty' := ⟨⊥, by
        change (p, q) ∉ M.hom ⊥
        rw [M.hom.map_bot, RelWeakeningRel.mem_bot]
        exact not_false⟩
      directed' := fun x hx y hy ↦ ⟨x ⊔ y, by
        change (p, q) ∉ M.hom (x ⊔ y)
        rw [M.hom.map_sup, RelWeakeningRel.mem_sup]
        push Not
        exact ⟨hx, hy⟩, le_sup_left, le_sup_right⟩ }
  let pair : Order.Ideal.PrimePair A :=
    { I := I₀
      F := F₀
      isCompl_I_F := by
        have hc : (I₀ : Set A)ᶜ = (F₀ : Set A) := by
          ext c
          exact not_not
        rw [← hc]
        exact isCompl_compl }
  ⟨F₀, pair.F_isPrime⟩

private theorem finset_inf_mem_primeFilter {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (U : PrimeFilterCarrier A) (F : Finset {a : A // a ∈ U}) :
    F.inf Subtype.val ∈ U := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty]
    exact U.top_mem
  | insert x s _ ih =>
    rw [Finset.inf_insert]
    exact U.inf_mem x.2 ih

private theorem finset_sup_notMem_primeFilter {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (U : PrimeFilterCarrier A) (F : Finset {b : A // b ∉ U}) :
    F.sup Subtype.val ∉ U := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact U.bot_notMem
  | insert x s _ ih =>
    rw [Finset.sup_insert, U.sup_mem_iff]
    push Not
    exact ⟨x.2, ih⟩

private def FrameRealizable (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A]
    (N : FrameNetwork (primeFilterFrame A)) : Prop :=
  ∃ (M : RelWeakeningModel A) (ι : N.nodes → M.Y),
    ∀ x y : N.nodes, ∀ c : A, c ∈ N.label x y ↔ (ι x, ι y) ∈ M.hom c

private theorem frameRealizable_isConsistent {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A]
    {N : FrameNetwork (primeFilterFrame A)} (hN : FrameRealizable A N) :
    N.IsConsistent := by
  obtain ⟨M, ι, hι⟩ := hN
  let _ : PartialOrder M.Y := M.instPO
  rw [FrameNetwork.isConsistent_iff]
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y z v hv w hw ↦ ?_⟩
  · change 1 ∈ N.label x x
    rw [hι x x 1, M.hom.map_one, RelWeakeningRel.mem_one]
  · have hxyE : (ι x, ι y) ∈ M.E :=
      (M.hom ⊤).subset_eqv ((hι x y ⊤).mp (N.label x y).top_mem)
    have hyxE : (ι y, ι x) ∈ M.E := M.hE_eq.symm hxyE
    ext c
    change c ∈ N.label x y ↔ c ∈ PrimeFilterCarrier.hat (N.label y x)
    rw [hι x y c, PrimeFilterCarrier.mem_hat, hι y x (~c), M.hom.map_tilde,
      RelWeakeningRel.mem_tilde]
    tauto
  · rw [hι x y (v * w), M.hom.map_mul, RelWeakeningRel.mem_mul]
    exact ⟨ι z, (hι x z v).mp hv, (hι z y w).mp hw⟩

private theorem frameRealizable_init {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hRel : ExistsRelWeakeningRep A) (U₀ : PrimeFilterCarrier A) :
    ∃ (N₀ : FrameNetwork (primeFilterFrame A)) (x₀ y₀ : N₀.nodes),
      N₀.label x₀ y₀ = U₀ ∧ FrameRealizable A N₀ := by
  classical
  rw [existsRelWeakeningRep_iff] at hRel
  obtain ⟨X, instPOX, E, hE_eq, hE_le, h, hinj⟩ := hRel
  let Idx : Type u := Finset ({a : A // a ∈ U₀} ⊕ {b : A // b ∉ U₀})
  let leftFin (i : Idx) : Finset {a : A // a ∈ U₀} :=
    i.biUnion fun x ↦ match x with | Sum.inl a => {a} | Sum.inr _ => ∅
  let rightFin (i : Idx) : Finset {b : A // b ∉ U₀} :=
    i.biUnion fun x ↦ match x with | Sum.inl _ => ∅ | Sum.inr b => {b}
  have hPair : ∀ i : Idx, ∃ p : X × X,
      p ∈ h ((leftFin i).inf Subtype.val) ∧ p ∉ h ((rightFin i).sup Subtype.val) := by
    intro i
    let a₀ := (leftFin i).inf Subtype.val
    let b₀ := (rightFin i).sup Subtype.val
    have ha₀ : a₀ ∈ U₀ := finset_inf_mem_primeFilter U₀ (leftFin i)
    have hb₀ : b₀ ∉ U₀ := finset_sup_notMem_primeFilter U₀ (rightFin i)
    have hnle : ¬(a₀ ≤ b₀) := fun hle ↦ hb₀ (U₀.mem_of_le hle ha₀)
    by_contra hAll
    push Not at hAll
    have hleH : h a₀ ≤ h b₀ := fun p hp ↦ hAll p hp
    have heqH : h (a₀ ⊓ b₀) = h a₀ := by
      rw [h.map_inf]
      exact inf_eq_left.mpr hleH
    exact hnle (inf_eq_left.mp (hinj heqH))
  obtain ⟨p₀, _⟩ := hPair ∅
  let M₀ : RelWeakeningModel A :=
    { Y := X
      instPO := instPOX
      nonempty := ⟨p₀.1⟩
      E := E
      hE_eq := hE_eq
      hE_le := hE_le
      hom := h }
  let 𝒰₀ : Ultrafilter Idx := Ultrafilter.of Filter.atTop
  let _ : PartialOrder (ultrapowerY X 𝒰₀) := ultrapowerPO X instPOX 𝒰₀
  let x₁ : ultrapowerY X 𝒰₀ :=
    Quotient.mk (ultrapowerSetoid X 𝒰₀) fun i ↦ (Classical.choose (hPair i)).1
  let y₁ : ultrapowerY X 𝒰₀ :=
    Quotient.mk (ultrapowerSetoid X 𝒰₀) fun i ↦ (Classical.choose (hPair i)).2
  have hxy_iff : ∀ c : A, c ∈ U₀ ↔ (x₁, y₁) ∈ ultrapowerHom M₀ 𝒰₀ c := by
    intro c
    rw [mem_ultrapowerHom_iff]
    refine ⟨fun hc ↦ ?_, fun hEv ↦ ?_⟩
    · let c' : {a : A // a ∈ U₀} := ⟨c, hc⟩
      have hEvI : ∀ᶠ i : Idx in (𝒰₀ : Filter Idx), c' ∈ leftFin i :=
        Filter.Eventually.filter_mono (Ultrafilter.of_le _)
          (Filter.eventually_atTop.mpr ⟨{Sum.inl c'}, fun s hs ↦
            Finset.mem_biUnion.mpr
              ⟨Sum.inl c', hs (Finset.mem_singleton_self _), Finset.mem_singleton_self _⟩⟩)
      filter_upwards [hEvI] with i hi
      exact h.monotone (Finset.inf_le hi) (Classical.choose_spec (hPair i)).1
    · by_contra hc
      let c' : {b : A // b ∉ U₀} := ⟨c, hc⟩
      have hEvO : ∀ᶠ i : Idx in (𝒰₀ : Filter Idx), c' ∈ rightFin i :=
        Filter.Eventually.filter_mono (Ultrafilter.of_le _)
          (Filter.eventually_atTop.mpr ⟨{Sum.inr c'}, fun s hs ↦
            Finset.mem_biUnion.mpr
              ⟨Sum.inr c', hs (Finset.mem_singleton_self _), Finset.mem_singleton_self _⟩⟩)
      have hfalse : ∀ᶠ _ : Idx in (𝒰₀ : Filter Idx), False := by
        filter_upwards [hEv, hEvO] with i h1 h2
        exact (Classical.choose_spec (hPair i)).2 (h.monotone (Finset.le_sup h2) h1)
      exact 𝒰₀.neBot.ne (Filter.eventually_false_iff_eq_bot.mp hfalse)
  have hxyE : (x₁, y₁) ∈ ultrapowerE M₀ 𝒰₀ :=
    (ultrapowerHom M₀ 𝒰₀ ⊤).subset_eqv ((hxy_iff ⊤).mp U₀.top_mem)
  let pts : ULift.{u} Bool → ultrapowerY X 𝒰₀ := fun b ↦ bif b.down then y₁ else x₁
  have hptsE : ∀ b₁ b₂ : ULift.{u} Bool, (pts b₁, pts b₂) ∈ ultrapowerE M₀ 𝒰₀ := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩
    · exact (ultrapowerE_eq M₀ 𝒰₀).refl x₁
    · exact hxyE
    · exact (ultrapowerE_eq M₀ 𝒰₀).symm hxyE
    · exact (ultrapowerE_eq M₀ 𝒰₀).refl y₁
  let N₀ : FrameNetwork (primeFilterFrame A) :=
    { nodes := ULift.{u} Bool
      label := fun b₁ b₂ ↦ (M₀.ultrapower 𝒰₀).pfOfPair (hptsE b₁ b₂) }
  refine ⟨N₀, ULift.up false, ULift.up true, ?_, M₀.ultrapower 𝒰₀, pts,
    fun b₁ b₂ c ↦ Iff.rfl⟩
  ext c
  change (x₁, y₁) ∈ ultrapowerHom M₀ 𝒰₀ c ↔ c ∈ U₀
  exact (hxy_iff c).symm

private theorem frameRealizable_step {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    {N : FrameNetwork (primeFilterFrame A)} (hN : FrameRealizable A N)
    (x y : N.nodes) (V W : PrimeFilterCarrier A)
    (hRMin : (primeFilterFrame A).RMin (N.label x y) V W) :
    ∃ (N' : FrameNetwork (primeFilterFrame A))
      (f : FrameNetwork.PrenetworkHom N N') (z : N'.nodes),
      N'.label (f x) z = V ∧ N'.label z (f y) = W ∧ FrameRealizable A N' := by
  classical
  obtain ⟨M, ι, hι⟩ := hN
  let _ : PartialOrder M.Y := M.instPO
  let Idx : Type u := Finset ({v : A // v ∈ V} ⊕ {w : A // w ∈ W})
  let leftFin (i : Idx) : Finset {v : A // v ∈ V} :=
    i.biUnion fun x ↦ match x with | Sum.inl v => {v} | Sum.inr _ => ∅
  let rightFin (i : Idx) : Finset {w : A // w ∈ W} :=
    i.biUnion fun x ↦ match x with | Sum.inl _ => ∅ | Sum.inr w => {w}
  have hWit : ∀ i : Idx, ∃ z : M.Y,
      (ι x, z) ∈ M.hom ((leftFin i).inf Subtype.val) ∧
        (z, ι y) ∈ M.hom ((rightFin i).inf Subtype.val) := by
    intro i
    have hv : (leftFin i).inf Subtype.val ∈ V := finset_inf_mem_primeFilter V (leftFin i)
    have hw : (rightFin i).inf Subtype.val ∈ W := finset_inf_mem_primeFilter W (rightFin i)
    have hmul : (leftFin i).inf Subtype.val * (rightFin i).inf Subtype.val ∈ N.label x y :=
      hRMin.r _ hv _ hw
    have hmem := (hι x y _).mp hmul
    rw [M.hom.map_mul, RelWeakeningRel.mem_mul] at hmem
    exact hmem
  let 𝒰_VW : Ultrafilter Idx := Ultrafilter.of Filter.atTop
  let _ : PartialOrder (ultrapowerY M.Y 𝒰_VW) := ultrapowerPO M.Y M.instPO 𝒰_VW
  let zStar : ultrapowerY M.Y 𝒰_VW :=
    Quotient.mk (ultrapowerSetoid M.Y 𝒰_VW) fun i ↦ Classical.choose (hWit i)
  have hxzE : (M.diag 𝒰_VW (ι x), zStar) ∈ ultrapowerE M 𝒰_VW := by
    rw [RelWeakeningModel.diag, mem_ultrapowerE_iff]
    exact Filter.Eventually.of_forall fun i ↦
      (M.hom _).subset_eqv (Classical.choose_spec (hWit i)).1
  have hzyE : (zStar, M.diag 𝒰_VW (ι y)) ∈ ultrapowerE M 𝒰_VW := by
    rw [RelWeakeningModel.diag, mem_ultrapowerE_iff]
    exact Filter.Eventually.of_forall fun i ↦
      (M.hom _).subset_eqv (Classical.choose_spec (hWit i)).2
  let U_z := (M.ultrapower 𝒰_VW).pfOfPair hxzE
  let W_z := (M.ultrapower 𝒰_VW).pfOfPair hzyE
  have hUz_le_V : U_z ≤ V := by
    intro v hv
    let v' : {v : A // v ∈ V} := ⟨v, hv⟩
    have hEv : ∀ᶠ i : Idx in (𝒰_VW : Filter Idx), v' ∈ leftFin i :=
      Filter.Eventually.filter_mono (Ultrafilter.of_le _)
        (Filter.eventually_atTop.mpr ⟨{Sum.inl v'}, fun s hs ↦
          Finset.mem_biUnion.mpr
            ⟨Sum.inl v', hs (Finset.mem_singleton_self _), Finset.mem_singleton_self _⟩⟩)
    change ∀ᶠ i : Idx in (𝒰_VW : Filter Idx), (ι x, Classical.choose (hWit i)) ∈ M.hom v
    filter_upwards [hEv] with i hi
    exact M.hom.monotone (Finset.inf_le hi) (Classical.choose_spec (hWit i)).1
  have hWz_le_W : W_z ≤ W := by
    intro w hw
    let w' : {w : A // w ∈ W} := ⟨w, hw⟩
    have hEv : ∀ᶠ i : Idx in (𝒰_VW : Filter Idx), w' ∈ rightFin i :=
      Filter.Eventually.filter_mono (Ultrafilter.of_le _)
        (Filter.eventually_atTop.mpr ⟨{Sum.inr w'}, fun s hs ↦
          Finset.mem_biUnion.mpr
            ⟨Sum.inr w', hs (Finset.mem_singleton_self _), Finset.mem_singleton_self _⟩⟩)
    change ∀ᶠ i : Idx in (𝒰_VW : Filter Idx), (Classical.choose (hWit i), ι y) ∈ M.hom w
    filter_upwards [hEv] with i hi
    exact M.hom.monotone (Finset.inf_le hi) (Classical.choose_spec (hWit i)).2
  have hR_UzWz : (primeFilterFrame A).R (N.label x y) U_z W_z := by
    intro v hv w hw
    rw [hι x y (v * w), ← M.diag_mem_hom_iff 𝒰_VW (ι x) (ι y) (v * w),
      (ultrapowerHom M 𝒰_VW).map_mul, RelWeakeningRel.mem_mul]
    exact ⟨zStar, hv, hw⟩
  obtain ⟨hUz_eq, hWz_eq⟩ := hRMin.minimal hR_UzWz hUz_le_V hWz_le_W
  have hNodeE : ∀ u v : N.nodes, (M.diag 𝒰_VW (ι u), M.diag 𝒰_VW (ι v)) ∈ ultrapowerE M 𝒰_VW := by
    intro u v
    rw [M.diag_mem_E_iff]
    exact (M.hom ⊤).subset_eqv ((hι u v ⊤).mp (N.label u v).top_mem)
  let ι' : Option N.nodes → ultrapowerY M.Y 𝒰_VW
    | some u => M.diag 𝒰_VW (ι u)
    | none => zStar
  have hι'E : ∀ u v : Option N.nodes, (ι' u, ι' v) ∈ ultrapowerE M 𝒰_VW := by
    intro u v
    cases u with
    | some a =>
      cases v with
      | some b => exact hNodeE a b
      | none => exact (ultrapowerE_eq M 𝒰_VW).trans (hNodeE a x) hxzE
    | none =>
      cases v with
      | some b => exact (ultrapowerE_eq M 𝒰_VW).trans hzyE (hNodeE y b)
      | none => exact (ultrapowerE_eq M 𝒰_VW).refl zStar
  let N' : FrameNetwork (primeFilterFrame A) :=
    { nodes := Option N.nodes
      label := fun u v ↦ (M.ultrapower 𝒰_VW).pfOfPair (hι'E u v) }
  let f : FrameNetwork.PrenetworkHom N N' :=
    { toFun := Option.some
      injective := Option.some_injective N.nodes
      map_label := fun a b ↦ by
        ext c
        rw [hι a b c, ← M.diag_mem_hom_iff 𝒰_VW (ι a) (ι b) c]
        exact Iff.rfl }
  refine ⟨N', f, none, ?_, ?_, M.ultrapower 𝒰_VW, ι', fun u v c ↦ Iff.rfl⟩
  · ext c
    rw [← hUz_eq]
  · ext c
    rw [← hWz_eq]

private theorem existsWinsRepGame_imp_existsWinsFrameGame_primeFilterFrame
    (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A]
    (hRepGame : ExistsWinsRepGame A ⊤) :
    ExistsWinsFrameGame (primeFilterFrame A) ⊤ := by
  have hRel : ExistsRelWeakeningRep A :=
    existsRelWeakeningRep_iff_existsWinsRepGame_omega.mpr hRepGame
  rw [existsWinsFrameGame_top_iff]
  intro U₀
  obtain ⟨N₀, x₀, y₀, hN₀_lbl, hReal₀⟩ := frameRealizable_init hRel U₀
  refine ⟨N₀, x₀, y₀, hN₀_lbl, ?_⟩
  rw [existsWinsFrameGameInf_iff]
  refine ⟨FrameRealizable A, hReal₀, fun N hReal ↦ ?_⟩
  rw [FrameGameStep_iff]
  exact ⟨frameRealizable_isConsistent hReal, fun x y V W hRMin ↦
    frameRealizable_step hReal x y V W hRMin⟩

end AlgebraToFrameGame

/-! ### Proposition 11, $\mathsf{wkRA}_\omega = \mathsf{RwkRA}$, and Proposition 10 -/

section MainEquivalences

/-- **Proposition 11 (`main.tex:467-469`)**: for any bounded cyclic involutive unital
$d\ell$-magma $\mathcal{A}$, $\exists$ has a winning strategy in the $\omega$-round frame game
$G(\mathcal{F}(\mathcal{A}))$ if and only if $\exists$ has a winning strategy in the
$\omega$-round representation game $\Gamma_\omega(\mathcal{A})$. -/
theorem existsWinsFrameGame_primeFilterFrame_iff_existsWinsRepGame
    (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    ExistsWinsFrameGame (primeFilterFrame A) ⊤ ↔ ExistsWinsRepGame A ⊤ :=
  ⟨existsWinsFrameGame_primeFilterFrame_imp_existsWinsRepGame A,
   existsWinsRepGame_imp_existsWinsFrameGame_primeFilterFrame A⟩

/-- **Identity $\mathsf{wkRA}_\omega = \mathsf{RwkRA}$ (`main.tex:496`)**: $\mathcal{A}$ lies in
$\mathsf{wkRA}_\omega$ (`InWkRA ⊤ A`) if and only if $\mathcal{A}$ belongs to the quasivariety
$\mathsf{RwkRA} = \mathbb{SP}\{\mathbf{wk}(X, \le)\}$ (`IsSubdirectWeakeningRep A`). -/
theorem inWkRA_top_iff_isSubdirectWeakeningRep
    (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    InWkRA ⊤ A ↔ IsSubdirectWeakeningRep A :=
  (inWkRA_top_iff A).trans
    ((existsWinsFrameGame_primeFilterFrame_iff_existsWinsRepGame A).trans
      isSubdirectWeakeningRep_iff_existsWinsRepGame_omega.symm)

/-- Every single-poset representable algebra lies in $\mathsf{wkRA}_\omega$. -/
theorem IsRepresentable.inWkRA_top {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : IsRepresentable A) : InWkRA ⊤ A :=
  (inWkRA_top_iff_isSubdirectWeakeningRep A).mpr h.toSubdirectWeakeningRep

private abbrev frameNetworkToLowerSetNetwork {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A]
    (M : FrameNetwork (primeFilterFrame A)) (hCons : M.IsConsistent) :
    Network (LowerSet (PrimeFilterCarrier A)) where
  nodes := M.nodes
  label x y := {S : LowerSet (PrimeFilterCarrier A) | M.label x y ∈ S}
  one_mem x :=
    show M.label x x ∈ relevanceFrameOne (primeFilterFrame A) from
      ⟨M.label x x, hCons.diag_I x, le_rfl⟩
  top_mem x y :=
    @LowerSet.mem_top (PrimeFilterCarrier A)
      (primeFilterFrame A).toPartialOrder.toLE (M.label x y)

private def frameNetworkHomToLowerSetHom {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    {M M' : FrameNetwork (primeFilterFrame A)}
    (hCons : M.IsConsistent) (hCons' : M'.IsConsistent)
    (f : FrameNetwork.PrenetworkHom M M') :
    Network.PrenetworkHom
      (frameNetworkToLowerSetNetwork M hCons) (frameNetworkToLowerSetNetwork M' hCons') where
  toFun := f.toFun
  injective := f.injective
  map_label x y S hS := by
    change M'.label (f x) (f y) ∈ S
    rw [← f.map_label x y]
    exact hS

private theorem existsWinsFrameGame_imp_existsWinsRepGame_lowerSet
    (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A]
    (hWin : ExistsWinsFrameGame (primeFilterFrame A) ⊤) :
    ExistsWinsRepGame (LowerSet (PrimeFilterCarrier A)) ⊤ := by
  rw [existsWinsRepGame_iff]
  rw [existsWinsFrameGame_top_iff] at hWin
  intro S T hST
  obtain ⟨U₀, hU₀S, hU₀T⟩ : ∃ U₀ : PrimeFilterCarrier A, U₀ ∈ S ∧ U₀ ∉ T := by
    by_contra hAll
    push Not at hAll
    exact hST fun U hUS ↦ hAll U hUS
  obtain ⟨M₀, x₀, y₀, hM₀_lbl, hWin₀⟩ := hWin U₀
  rw [existsWinsFrameGameInf_iff] at hWin₀
  obtain ⟨P_F, hP₀, hStepF⟩ := hWin₀
  have hStepF' : ∀ M, P_F M →
      M.IsConsistent ∧
        ∀ (x y : M.nodes) (a b : PrimeFilterCarrier A),
          (primeFilterFrame A).RMin (M.label x y) a b →
          ∃ (M' : FrameNetwork (primeFilterFrame A))
            (f : FrameNetwork.PrenetworkHom M M') (z : M'.nodes),
            M'.label (f x) z = a ∧ M'.label z (f y) = b ∧ P_F M' :=
    fun M hPM ↦ (FrameGameStep_iff _ _ _).mp (hStepF M hPM)
  have hCons₀ : M₀.IsConsistent := (hStepF' M₀ hP₀).1
  let N₀ := frameNetworkToLowerSetNetwork M₀ hCons₀
  have hSN₀ : S ∈ N₀.label x₀ y₀ := by
    change M₀.label x₀ y₀ ∈ S
    rw [hM₀_lbl]
    exact hU₀S
  have hnTN₀ : ~T ∈ N₀.label y₀ x₀ := by
    change M₀.label y₀ x₀ ∉ {U : PrimeFilterCarrier A | (primeFilterFrame A).hat U ∈ T}
    intro hmem
    change (primeFilterFrame A).hat (M₀.label y₀ x₀) ∈ T at hmem
    rw [← hCons₀.label_symm x₀ y₀, hM₀_lbl] at hmem
    exact hU₀T hmem
  let P_B : Network (LowerSet (PrimeFilterCarrier A)) → Prop := fun N ↦
    ∃ (M : FrameNetwork (primeFilterFrame A)) (hCons : M.IsConsistent),
      P_F M ∧ N = frameNetworkToLowerSetNetwork M hCons
  refine ⟨N₀, x₀, y₀, hSN₀, hnTN₀, ?_⟩
  rw [existsWinsFrom_top, existsWinsFromInf_iff]
  refine ⟨P_B, ⟨M₀, hCons₀, hP₀, rfl⟩, ?_⟩
  rintro N ⟨M, hCons, hPM, rfl⟩
  rw [repGameStep_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Network.isConsistent_iff]
    intro x y R hR hnR
    change M.label y x ∉ {U : PrimeFilterCarrier A | (primeFilterFrame A).hat U ∈ R} at hnR
    apply hnR
    change (primeFilterFrame A).hat (M.label y x) ∈ R
    rw [← hCons.label_symm x y]
    exact hR
  · intro x y R S₁ S₂ hR hle
    have hS : M.label x y ∈ S₁ ⊔ S₂ := hle hR
    rcases (LowerSet.mem_sup_iff.mp hS) with h1 | h2
    · exact ⟨frameNetworkToLowerSetNetwork M hCons, Network.PrenetworkHom.id _, Or.inl h1,
        M, hCons, hPM, rfl⟩
    · exact ⟨frameNetworkToLowerSetNetwork M hCons, Network.PrenetworkHom.id _, Or.inr h2,
        M, hCons, hPM, rfl⟩
  · intro x y R R' hR'
    by_cases hR : M.label x y ∈ R
    · exact ⟨frameNetworkToLowerSetNetwork M hCons, Network.PrenetworkHom.id _, Or.inl hR,
        M, hCons, hPM, rfl⟩
    · refine ⟨frameNetworkToLowerSetNetwork M hCons, Network.PrenetworkHom.id _, Or.inr ?_,
        M, hCons, hPM, rfl⟩
      change M.label y x ∈ R'
      rw [hR']
      change M.label y x ∉ {U : PrimeFilterCarrier A | (primeFilterFrame A).hat U ∈ R}
      intro hmem
      change (primeFilterFrame A).hat (M.label y x) ∈ R at hmem
      rw [← hCons.label_symm x y] at hmem
      exact hR hmem
  · intro x y z R₁ R₂ hR₁ hR₂
    refine ⟨frameNetworkToLowerSetNetwork M hCons, Network.PrenetworkHom.id _, ?_,
      M, hCons, hPM, rfl⟩
    exact ⟨M.label x y, hR₁, M.label y z, hR₂, hCons.tri_R x z y⟩
  · intro x y R S₁ S₂ hR heq
    have hMul : M.label x y ∈ S₁ * S₂ := by
      rw [← heq]
      exact hR
    obtain ⟨V, hVS₁, W, hWS₂, hRVW⟩ := hMul
    obtain ⟨V', W', hV'V, hW'W, hRMin⟩ := primeFilterFrame_exists_rMin hRVW
    obtain ⟨M', f, z, hxz, hzy, hPM'⟩ := (hStepF' M hPM).2 x y V' W' hRMin
    have hCons' : M'.IsConsistent := (hStepF' M' hPM').1
    refine ⟨frameNetworkToLowerSetNetwork M' hCons',
      frameNetworkHomToLowerSetHom hCons hCons' f, z, ?_, ?_, M', hCons', hPM', rfl⟩
    · change M'.label (f x) z ∈ S₁
      rw [hxz]
      exact S₁.lower hV'V hVS₁
    · change M'.label z (f y) ∈ S₂
      rw [hzy]
      exact S₂.lower hW'W hWS₂

/-- **Proposition 10 (`main.tex:440-442`)**: a bounded cyclic involutive unital $d\ell$-magma
$\mathcal{A}$ belongs to $\mathsf{RwkRA}$ (`IsSubdirectWeakeningRep A`) if and only if its
canonical extension `LowerSet (PrimeFilterCarrier A)` belongs to $\mathsf{RwkRA}$. -/
theorem isSubdirectWeakeningRep_canonicalExtension_iff
    (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    IsSubdirectWeakeningRep (LowerSet (PrimeFilterCarrier A)) ↔ IsSubdirectWeakeningRep A := by
  refine ⟨fun hCan ↦ ?_, fun hA ↦ ?_⟩
  · rw [isSubdirectWeakeningRep_iff] at hCan ⊢
    obtain ⟨I, X, instPO, h, hinj⟩ := hCan
    exact ⟨I, X, instPO, fun i ↦ (h i).comp (canonicalExtensionHom A),
      fun a b hab ↦ canonicalExtensionHom_injective A
        (hinj _ _ fun i ↦ hab i)⟩
  · have hFrameWin : ExistsWinsFrameGame (primeFilterFrame A) ⊤ :=
      (existsWinsFrameGame_primeFilterFrame_iff_existsWinsRepGame A).mpr
        (isSubdirectWeakeningRep_iff_existsWinsRepGame_omega.mp hA)
    exact isSubdirectWeakeningRep_iff_existsWinsRepGame_omega.mpr
      (existsWinsFrameGame_imp_existsWinsRepGame_lowerSet A hFrameWin)

end MainEquivalences

end Papers.arxiv_2301_02213
