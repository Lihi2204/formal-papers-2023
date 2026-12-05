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

public import Papers.arxiv_2301_02213.RelevanceFrames

import Mathlib.Order.PrimeSeparator
import Mathlib.Order.Zorn

/-!
# Frame Networks, Frame Games, and Pebble Approximations $\mathsf{wkRA}_m$

Frame networks on relevance frames, the minimal-witness relation $R^{\min}$, the infinite frame
game $G(\mathcal{F})$, the $m$-pebble frame games $G^m(\mathcal{F})$ for $2 \le m \le \omega$,
and the abstract approximation classes $\mathsf{wkRA}_m$ and $\mathsf{wkRA} = \mathsf{wkRA}_4$.

## Main declarations

- `RelevanceFrame.RMin`, `primeFilterFrame_exists_rMin`: minimal witness triples
  $R^{\min}(a, b, c)$ and Zorn refinement in $\mathcal{F}(\mathcal{A})$.
- `FrameNetwork`, `FrameNetwork.IsConsistent`, `FrameNetwork.PrenetworkHom`,
  `FrameNetwork.IsPrenetwork`: labelled frame networks, consistency, and prenetwork embeddings.
- `FrameGameStep`, `ExistsWinsFrameGameNat`, `ExistsWinsFrameGameInf`, `ExistsWinsFrameGameFrom`,
  `ExistsWinsFrameGame`: finite-round and $\omega$-round frame games $G(\mathcal{F})$.
- `WithinPebbleBound`, `PebbleFrameGameStep`, `ExistsWinsPebbleFrameGame`,
  `existsWinsPebbleFrameGame_top_iff`: $m$-pebble frame games $G^m(\mathcal{F})$ and
  $G^\omega(\mathcal{F}) \iff G(\mathcal{F})$.
- `InWkRA`, `InWkRA4`, `inWkRA_antitone`, `inWkRA_top_iff`: abstract classes
  $\mathsf{wkRA}_\omega \subseteq \dots \subseteq \mathsf{wkRA}_4 \subseteq \mathsf{wkRA}_3
  \subseteq \mathsf{wkRA}_2$.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 3
(`main.tex:449-500`) and Section 4 (`main.tex:525-526`):
- `main.tex:525-526`: `RelevanceFrame.RMin`, `primeFilterFrame_exists_rMin`.
- `main.tex:449-455`: `FrameNetwork`, `FrameNetwork.IsConsistent`, `FrameNetwork.PrenetworkHom`,
  `FrameNetwork.IsPrenetwork`.
- `main.tex:457-465`: `FrameGameStep`, `ExistsWinsFrameGameNat`, `ExistsWinsFrameGameInf`,
  `ExistsWinsFrameGameFrom`, `ExistsWinsFrameGame`.
- `main.tex:479-500`: `WithinPebbleBound`, `PebbleFrameGameStep`, `ExistsWinsPebbleFrameGame`,
  `existsWinsPebbleFrameGame_top_iff`, `InWkRA`, `InWkRA4`, `inWkRA_antitone`, `inWkRA_top_iff`.

## Standard axioms

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

universe u v

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma

/-! ### Minimal Witness Relation $R^{\min}$ -/

namespace RelevanceFrame

/-- Minimal witness relation $R^{\min}(a, b, c)$ on a relevance frame $\mathcal{F}$:
$R(a, b, c)$ holds and $(b, c)$ is minimal under $\le$ among pairs witnessing $R(a, -, -)$. -/
def RMin {F : Type u} (ℱ : RelevanceFrame F) (a b c : F) : Prop :=
  let _ : PartialOrder F := ℱ.toPartialOrder
  ℱ.R a b c ∧ ∀ b' c' : F, ℱ.R a b' c' → b' ≤ b → c' ≤ c → b' = b ∧ c' = c

/-- Definitional equivalence for `RelevanceFrame.RMin`. -/
theorem rMin_iff {F : Type u} (ℱ : RelevanceFrame F) (a b c : F) :
    let _ : PartialOrder F := ℱ.toPartialOrder
    ℱ.RMin a b c ↔
      ℱ.R a b c ∧ ∀ b' c' : F, ℱ.R a b' c' → b' ≤ b → c' ≤ c → b' = b ∧ c' = c :=
  Iff.rfl

/-- Underlying ternary relation `ℱ.R a b c` from `ℱ.RMin a b c`. -/
theorem RMin.r {F : Type u} {ℱ : RelevanceFrame F} {a b c : F} (h : ℱ.RMin a b c) : ℱ.R a b c :=
  h.1

/-- Minimality property from `ℱ.RMin a b c`. -/
theorem RMin.minimal {F : Type u} {ℱ : RelevanceFrame F} {a b c b' c' : F}
    (h : ℱ.RMin a b c) (hR : ℱ.R a b' c')
    (hb : ℱ.toPartialOrder.le b' b) (hc : ℱ.toPartialOrder.le c' c) : b' = b ∧ c' = c :=
  h.2 b' c' hR hb hc

end RelevanceFrame

section PrimeFilterRMin

private def primeFilterOfUnionChain {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    {c : Set (Set A)} (hc : IsChain (· ⊆ ·) c) {F₀ : Set A} (hF₀ : F₀ ∈ c)
    (hMem : ∀ F ∈ c, ∃ U : PrimeFilterCarrier A, (U : Set A) = F) :
    PrimeFilterCarrier A :=
  let M : Set A := ⋃₀ c
  have hTop : (⊤ : A) ∈ M := by
    obtain ⟨U₀, hU₀⟩ := hMem F₀ hF₀
    exact Set.subset_sUnion_of_mem hF₀ (hU₀ ▸ SetLike.mem_coe.mpr U₀.top_mem)
  have hBot : (⊥ : A) ∉ M := by
    rintro ⟨F, hFc, hbotF⟩
    obtain ⟨U, hU⟩ := hMem F hFc
    exact U.bot_notMem (SetLike.mem_coe.mp (hU.symm ▸ hbotF))
  have hUp : ∀ {x y : A}, x ≤ y → x ∈ M → y ∈ M := by
    rintro x y hxy ⟨F, hFc, hxF⟩
    obtain ⟨U, hU⟩ := hMem F hFc
    exact ⟨F, hFc, hU ▸ SetLike.mem_coe.mpr (U.mem_of_le hxy (SetLike.mem_coe.mp (hU.symm ▸ hxF)))⟩
  have hInf : ∀ {x y : A}, x ∈ M → y ∈ M → x ⊓ y ∈ M := by
    rintro x y ⟨F₁, hF₁c, hxF₁⟩ ⟨F₂, hF₂c, hyF₂⟩
    have hSubUnion : ∀ {F : Set A}, F ∈ c → x ∈ F → y ∈ F → x ⊓ y ∈ M := fun {F} hFc hx hy ↦ by
      obtain ⟨U, hU⟩ := hMem F hFc
      exact ⟨F, hFc, hU ▸ SetLike.mem_coe.mpr
        (U.inf_mem (SetLike.mem_coe.mp (hU.symm ▸ hx)) (SetLike.mem_coe.mp (hU.symm ▸ hy)))⟩
    by_cases hEq : F₁ = F₂
    · exact hSubUnion hF₁c hxF₁ (hEq ▸ hyF₂)
    · rcases hc hF₁c hF₂c hEq with hSub | hSub
      · exact hSubUnion hF₂c (hSub hxF₁) hyF₂
      · exact hSubUnion hF₁c hxF₁ (hSub hyF₂)
  have hSup : ∀ {x y : A}, x ⊔ y ∈ M → x ∈ M ∨ y ∈ M := by
    rintro x y ⟨F, hFc, hxyF⟩
    obtain ⟨U, hU⟩ := hMem F hFc
    rcases (U.sup_mem_iff x y).mp (SetLike.mem_coe.mp (hU.symm ▸ hxyF)) with hx | hy
    · exact Or.inl ⟨F, hFc, hU ▸ SetLike.mem_coe.mpr hx⟩
    · exact Or.inr ⟨F, hFc, hU ▸ SetLike.mem_coe.mpr hy⟩
  let F_M : Order.PFilter A := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := M) ⟨⊤, hTop⟩
      (fun x hx y hy ↦ ⟨x ⊓ y, hInf hx hy, inf_le_left, inf_le_right⟩) (fun hxy hx ↦ hUp hxy hx)
  let I_M : Order.Ideal A :=
    { carrier := Mᶜ
      lower' := fun _ _ hxy hy hx ↦ hy (hUp hxy hx)
      nonempty' := ⟨⊥, hBot⟩
      directed' := fun x hx y hy ↦
        ⟨x ⊔ y, fun hxy ↦ (hSup hxy).elim hx hy, le_sup_left, le_sup_right⟩ }
  let pair : Order.Ideal.PrimePair A :=
    { I := I_M
      F := F_M
      isCompl_I_F := by
        have hc : (I_M : Set A)ᶜ = (F_M : Set A) := by
          ext t
          exact not_not
        rw [← hc]
        exact isCompl_compl }
  ⟨F_M, pair.F_isPrime⟩

private theorem zorn_primeFilter_rel {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (P : PrimeFilterCarrier A → Prop) (U₀ : PrimeFilterCarrier A) (hP₀ : P U₀)
    (hUnion : ∀ (c : Set (Set A)), IsChain (· ⊆ ·) c →
      (∀ F ∈ c, ∃ U : PrimeFilterCarrier A, (U : Set A) = F ∧ P U) →
      ∀ U_M : PrimeFilterCarrier A, (U_M : Set A) = ⋃₀ c → P U_M) :
    ∃ U' : PrimeFilterCarrier A, U' ≤ U₀ ∧ P U' ∧
      ∀ U₁ : PrimeFilterCarrier A, P U₁ → U₁ ≤ U' → U₁ = U' := by
  let 𝒮 : Set (Set A) :=
    {F : Set A | ∃ U₁ : PrimeFilterCarrier A, (U₁ : Set A) = F ∧ (U₀ : Set A) ⊆ F ∧ P U₁}
  obtain ⟨_, _, hMax⟩ := zorn_subset_nonempty 𝒮 (fun c hc𝒮 hc ⟨F₀, hF₀c⟩ ↦ by
    let U_M := primeFilterOfUnionChain hc hF₀c fun F hFc ↦ by
      obtain ⟨U₁, hU₁, _, _⟩ := hc𝒮 hFc
      exact ⟨U₁, hU₁⟩
    have hUMeq : (U_M : Set A) = ⋃₀ c := by
      ext t
      exact Iff.rfl
    refine ⟨(U_M : Set A), ⟨U_M, rfl, ?_, hUnion c hc (fun F hFc ↦ ?_) U_M hUMeq⟩,
      fun F hFc ↦ hUMeq ▸ Set.subset_sUnion_of_mem hFc⟩
    · obtain ⟨_, _, hU₀F₀, _⟩ := hc𝒮 hF₀c
      exact hUMeq ▸ Set.Subset.trans hU₀F₀ (Set.subset_sUnion_of_mem hF₀c)
    · obtain ⟨U₁, hU₁, _, hPU₁⟩ := hc𝒮 hFc
      exact ⟨U₁, hU₁, hPU₁⟩)
    (U₀ : Set A) ⟨U₀, rfl, Set.Subset.rfl, hP₀⟩
  obtain ⟨U', hU'eq, hU₀U', hPU'⟩ := hMax.prop
  refine ⟨U', PrimeFilterCarrier.le_iff.mpr (hU'eq ▸ hU₀U'), hPU', fun U₁ hPU₁ hU₁U' ↦ ?_⟩
  apply SetLike.ext'
  rw [hU'eq]
  have hSub : (U' : Set A) ⊆ U₁ := hU₁U'
  exact hMax.eq_of_ge ⟨U₁, rfl, Set.Subset.trans (hU'eq ▸ hU₀U') hSub, hPU₁⟩ (hU'eq ▸ hSub)

/-- Existence of minimal witnesses (`main.tex:526`): in `primeFilterFrame A`, any triple
`R U V W` refines to `RMin U V' W'` with `V' ≤ V` and `W' ≤ W`. -/
theorem primeFilterFrame_exists_rMin {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    {U V W : PrimeFilterCarrier A} (hR : (primeFilterFrame A).R U V W) :
    ∃ V' W' : PrimeFilterCarrier A, V' ≤ V ∧ W' ≤ W ∧ (primeFilterFrame A).RMin U V' W' := by
  obtain ⟨V', hV'V, hRV'W, hMinV⟩ := zorn_primeFilter_rel (fun V₁ ↦ (primeFilterFrame A).R U V₁ W)
    V hR fun c _ hMem V_M hVMeq v hv w hwW ↦ by
      obtain ⟨F, hFc, hvF⟩ := hVMeq ▸ (show v ∈ (V_M : Set A) from hv)
      obtain ⟨V₁, hV₁, hRV₁⟩ := hMem F hFc
      exact hRV₁ v (SetLike.mem_coe.mp (hV₁.symm ▸ hvF)) w hwW
  obtain ⟨W', hW'W, hRV'W', hMinW⟩ := zorn_primeFilter_rel (fun W₁ ↦ (primeFilterFrame A).R U V' W₁)
    W hRV'W fun c _ hMem W_M hWMeq v hvV' w hw ↦ by
      obtain ⟨G, hGc, hwG⟩ := hWMeq ▸ (show w ∈ (W_M : Set A) from hw)
      obtain ⟨W₁, hW₁, hRW₁⟩ := hMem G hGc
      exact hRW₁ v hvV' w (SetLike.mem_coe.mp (hW₁.symm ▸ hwG))
  refine ⟨V', W', hV'V, hW'W, hRV'W', fun V₁ W₁ hR₁ hV₁V' hW₁W' ↦ ?_⟩
  have hV₁eq := hMinV V₁ ((primeFilterFrame A).r_up_third U V₁ W₁ W (hW₁W'.trans hW'W) hR₁) hV₁V'
  subst hV₁eq
  exact ⟨rfl, hMinW W₁ hR₁ hW₁W'⟩

end PrimeFilterRMin

/-! ### Frame Networks -/

section FrameNetworks

/-- A *frame network* $\mathcal{N} = (N, \lambda)$ over a relevance frame $\mathcal{F}$,
consisting of a node set `nodes` and pairwise edge labelling $\lambda : N^2 \to F$. -/
structure FrameNetwork {F : Type u} (ℱ : RelevanceFrame F) : Type (u + 1) where
  /-- Underlying node set. -/
  nodes : Type u
  /-- Pairwise edge labelling function $\lambda : N^2 \to F$. -/
  label : nodes → nodes → F

namespace FrameNetwork

variable {F : Type u} {ℱ : RelevanceFrame F}

/-- Consistency of a frame network $\mathcal{N} = (N, \lambda)$: diagonal labels satisfy
$I(\lambda(x, x))$, opposite edges satisfy $\lambda(x, y) = \widehat{\lambda(y, x)}$, and all
triangles satisfy $R(\lambda(x, y), \lambda(x, z), \lambda(z, y))$. -/
def IsConsistent (N : FrameNetwork ℱ) : Prop :=
  (∀ x : N.nodes, ℱ.I (N.label x x)) ∧
    (∀ x y : N.nodes, N.label x y = ℱ.hat (N.label y x)) ∧
    (∀ x y z : N.nodes, ℱ.R (N.label x y) (N.label x z) (N.label z y))

/-- Definitional characterization of `FrameNetwork.IsConsistent`. -/
theorem isConsistent_iff (N : FrameNetwork ℱ) :
    N.IsConsistent ↔
      (∀ x : N.nodes, ℱ.I (N.label x x)) ∧
        (∀ x y : N.nodes, N.label x y = ℱ.hat (N.label y x)) ∧
        (∀ x y z : N.nodes, ℱ.R (N.label x y) (N.label x z) (N.label z y)) :=
  Iff.rfl

/-- Diagonal identity property of a consistent frame network. -/
theorem IsConsistent.diag_I {N : FrameNetwork ℱ} (h : N.IsConsistent) (x : N.nodes) :
    ℱ.I (N.label x x) :=
  h.1 x

/-- Opposite-edge involution property of a consistent frame network. -/
theorem IsConsistent.label_symm {N : FrameNetwork ℱ} (h : N.IsConsistent) (x y : N.nodes) :
    N.label x y = ℱ.hat (N.label y x) :=
  h.2.1 x y

/-- Triangle composition property of a consistent frame network. -/
theorem IsConsistent.tri_R {N : FrameNetwork ℱ} (h : N.IsConsistent) (x y z : N.nodes) :
    ℱ.R (N.label x y) (N.label x z) (N.label z y) :=
  h.2.2 x y z

/-- An injective label-preserving embedding witnessing $\mathcal{N}_1 \subseteq \mathcal{N}_2$
($\lambda_1 = \lambda_2 \upharpoonright_{N_1^2}$). -/
@[ext]
structure PrenetworkHom (N₁ N₂ : FrameNetwork ℱ) : Type u where
  /-- Underlying map on nodes. -/
  toFun : N₁.nodes → N₂.nodes
  /-- Injectivity on nodes. -/
  injective : Function.Injective toFun
  /-- Exact preservation of edge labels. -/
  map_label : ∀ x y : N₁.nodes, N₁.label x y = N₂.label (toFun x) (toFun y)

instance {N₁ N₂ : FrameNetwork ℱ} :
    CoeFun (PrenetworkHom N₁ N₂) (fun _ ↦ N₁.nodes → N₂.nodes) where
  coe := PrenetworkHom.toFun

/-- Identity prenetwork embedding. -/
def PrenetworkHom.id (N : FrameNetwork ℱ) : PrenetworkHom N N where
  toFun (x : N.nodes) := x
  injective := Function.injective_id
  map_label _ _ := rfl

/-- Application of `PrenetworkHom.id`. -/
@[simp]
theorem PrenetworkHom.id_apply (N : FrameNetwork ℱ) (x : N.nodes) :
    PrenetworkHom.id N x = x := by rfl

/-- Composition of prenetwork embeddings. -/
def PrenetworkHom.comp {N₁ N₂ N₃ : FrameNetwork ℱ}
    (g : PrenetworkHom N₂ N₃) (f : PrenetworkHom N₁ N₂) : PrenetworkHom N₁ N₃ where
  toFun x := g (f x)
  injective := g.injective.comp f.injective
  map_label x y := (f.map_label x y).trans (g.map_label (f x) (f y))

/-- Application of `PrenetworkHom.comp`. -/
@[simp]
theorem PrenetworkHom.comp_apply {N₁ N₂ N₃ : FrameNetwork ℱ}
    (g : PrenetworkHom N₂ N₃) (f : PrenetworkHom N₁ N₂) (x : N₁.nodes) :
    g.comp f x = g (f x) := by rfl

/-- $\mathcal{N}_1$ is a *prenetwork* of $\mathcal{N}_2$ ($\mathcal{N}_1 \subseteq \mathcal{N}_2$).
-/
def IsPrenetwork (N₁ N₂ : FrameNetwork ℱ) : Prop :=
  Nonempty (PrenetworkHom N₁ N₂)

/-- Definitional characterization of `FrameNetwork.IsPrenetwork`. -/
theorem isPrenetwork_iff (N₁ N₂ : FrameNetwork ℱ) :
    N₁.IsPrenetwork N₂ ↔ Nonempty (PrenetworkHom N₁ N₂) :=
  Iff.rfl

/-- Reflexivity of the prenetwork relation. -/
theorem IsPrenetwork.refl (N : FrameNetwork ℱ) : N.IsPrenetwork N := ⟨PrenetworkHom.id N⟩

/-- Transitivity of the prenetwork relation. -/
theorem IsPrenetwork.trans {N₁ N₂ N₃ : FrameNetwork ℱ}
    (h₁ : N₁.IsPrenetwork N₂) (h₂ : N₂.IsPrenetwork N₃) : N₁.IsPrenetwork N₃ := by
  obtain ⟨f⟩ := h₁
  obtain ⟨g⟩ := h₂
  exact ⟨g.comp f⟩

/-- Consistency is inherited along prenetwork embeddings. -/
theorem IsConsistent.of_prenetworkHom {N₁ N₂ : FrameNetwork ℱ}
    (h₂ : N₂.IsConsistent) (f : PrenetworkHom N₁ N₂) : N₁.IsConsistent :=
  ⟨fun x ↦ f.map_label x x ▸ h₂.1 (f x),
   fun x y ↦ by
     rw [f.map_label x y, f.map_label y x]
     exact h₂.2.1 (f x) (f y),
   fun x y z ↦ by
     rw [f.map_label x y, f.map_label x z, f.map_label z y]
     exact h₂.2.2 (f x) (f y) (f z)⟩

/-- Consistency is inherited by prenetworks. -/
theorem IsConsistent.of_prenetwork {N₁ N₂ : FrameNetwork ℱ}
    (h₂ : N₂.IsConsistent) (hsub : N₁.IsPrenetwork N₂) : N₁.IsConsistent := by
  obtain ⟨f⟩ := hsub
  exact h₂.of_prenetworkHom f

/-- Induced subnetwork on a subset `S : Set N.nodes`. -/
@[expose] def subnetwork (N : FrameNetwork ℱ) (S : Set N.nodes) : FrameNetwork ℱ where
  nodes := S
  label x y := N.label x.1 y.1

/-- Canonical prenetwork embedding from `N.subnetwork S` into `N`. -/
def subnetworkHom (N : FrameNetwork ℱ) (S : Set N.nodes) : PrenetworkHom (N.subnetwork S) N where
  toFun x := x.1
  injective := Subtype.val_injective
  map_label _ _ := rfl

/-- Application of `FrameNetwork.subnetworkHom`. -/
@[simp]
theorem subnetworkHom_apply (N : FrameNetwork ℱ) (S : Set N.nodes)
    (x : (N.subnetwork S).nodes) :
    N.subnetworkHom S x = x.1 := by rfl

end FrameNetwork

end FrameNetworks

/-! ### Frame Game $G(\mathcal{F})$ and $m$-Pebble Frame Games $G^m(\mathcal{F})$ -/

section FrameGames

/-- Single-step condition for $\exists$ in the frame game $G(\mathcal{F})$ from network `M` into
continuation predicate `P`. -/
def FrameGameStep {F : Type u} (ℱ : RelevanceFrame F)
    (P : FrameNetwork ℱ → Prop) (M : FrameNetwork ℱ) : Prop :=
  M.IsConsistent ∧
    ∀ (x y : M.nodes) (a b : F), ℱ.RMin (M.label x y) a b →
      ∃ (M' : FrameNetwork ℱ) (f : FrameNetwork.PrenetworkHom M M') (z : M'.nodes),
        M'.label (f x) z = a ∧ M'.label z (f y) = b ∧ P M'

/-- Definitional characterization of `FrameGameStep`. -/
theorem FrameGameStep_iff {F : Type u} (ℱ : RelevanceFrame F)
    (P : FrameNetwork ℱ → Prop) (M : FrameNetwork ℱ) :
    FrameGameStep ℱ P M ↔
      M.IsConsistent ∧
        ∀ (x y : M.nodes) (a b : F), ℱ.RMin (M.label x y) a b →
          ∃ (M' : FrameNetwork ℱ) (f : FrameNetwork.PrenetworkHom M M') (z : M'.nodes),
            M'.label (f x) z = a ∧ M'.label z (f y) = b ∧ P M' :=
  Iff.rfl

/-- Finite-round continuation winning predicate for $\exists$ over $k < \omega$ remaining moves
in $G(\mathcal{F})$. -/
def ExistsWinsFrameGameNat {F : Type u} (ℱ : RelevanceFrame F) :
    ℕ → FrameNetwork ℱ → Prop
  | 0, N => N.IsConsistent
  | k + 1, N => FrameGameStep ℱ (ExistsWinsFrameGameNat ℱ k) N

/-- Zero-step base equation for `ExistsWinsFrameGameNat`. -/
@[simp]
theorem existsWinsFrameGameNat_zero {F : Type u} (ℱ : RelevanceFrame F)
    (N : FrameNetwork ℱ) :
    ExistsWinsFrameGameNat ℱ 0 N ↔ N.IsConsistent :=
  Iff.rfl

/-- Successor-step equation for `ExistsWinsFrameGameNat`. -/
@[simp]
theorem existsWinsFrameGameNat_succ {F : Type u} (ℱ : RelevanceFrame F)
    (k : ℕ) (N : FrameNetwork ℱ) :
    ExistsWinsFrameGameNat ℱ (k + 1) N ↔ FrameGameStep ℱ (ExistsWinsFrameGameNat ℱ k) N :=
  Iff.rfl

/-- Coinductive $\omega$-round continuation winning predicate for $\exists$ in $G(\mathcal{F})$. -/
def ExistsWinsFrameGameInf {F : Type u} (ℱ : RelevanceFrame F) (N : FrameNetwork ℱ) : Prop :=
  ∃ P : FrameNetwork ℱ → Prop, P N ∧ ∀ M : FrameNetwork ℱ, P M → FrameGameStep ℱ P M

/-- Definitional characterization of `ExistsWinsFrameGameInf`. -/
theorem existsWinsFrameGameInf_iff {F : Type u} (ℱ : RelevanceFrame F)
    (N : FrameNetwork ℱ) :
    ExistsWinsFrameGameInf ℱ N ↔
      ∃ P : FrameNetwork ℱ → Prop, P N ∧ ∀ M : FrameNetwork ℱ, P M → FrameGameStep ℱ P M :=
  Iff.rfl

/-- Continuation winning predicate for $\exists$ over $n \le \omega$ remaining moves in
$G(\mathcal{F})$. -/
def ExistsWinsFrameGameFrom {F : Type u} (ℱ : RelevanceFrame F) :
    WithTop ℕ → FrameNetwork ℱ → Prop
  | (k : ℕ), N => ExistsWinsFrameGameNat ℱ k N
  | ⊤, N => ExistsWinsFrameGameInf ℱ N

/-- Finite-horizon equation for `ExistsWinsFrameGameFrom`. -/
@[simp]
theorem existsWinsFrameGameFrom_coe {F : Type u} (ℱ : RelevanceFrame F)
    (k : ℕ) (N : FrameNetwork ℱ) :
    ExistsWinsFrameGameFrom ℱ k N ↔ ExistsWinsFrameGameNat ℱ k N :=
  Iff.rfl

/-- Infinite-horizon equation for `ExistsWinsFrameGameFrom`. -/
@[simp]
theorem existsWinsFrameGameFrom_top {F : Type u} (ℱ : RelevanceFrame F)
    (N : FrameNetwork ℱ) :
    ExistsWinsFrameGameFrom ℱ ⊤ N ↔ ExistsWinsFrameGameInf ℱ N :=
  Iff.rfl

/-- $\exists$ has a winning strategy in the $n$-round frame game ($n \le \omega$) on
$\mathcal{F}$. -/
def ExistsWinsFrameGame {F : Type u} (ℱ : RelevanceFrame F) (n : WithTop ℕ) : Prop :=
  ∀ a : F, ∃ (N₀ : FrameNetwork ℱ) (x y : N₀.nodes),
    N₀.label x y = a ∧ ExistsWinsFrameGameFrom ℱ n N₀

/-- Definitional characterization of `ExistsWinsFrameGame`. -/
theorem existsWinsFrameGame_iff {F : Type u} (ℱ : RelevanceFrame F) (n : WithTop ℕ) :
    ExistsWinsFrameGame ℱ n ↔
      ∀ a : F, ∃ (N₀ : FrameNetwork ℱ) (x y : N₀.nodes),
        N₀.label x y = a ∧ ExistsWinsFrameGameFrom ℱ n N₀ :=
  Iff.rfl

/-- Characterization of $\exists$ winning the $k$-round frame game ($k < \omega$). -/
theorem existsWinsFrameGame_coe_iff {F : Type u} (ℱ : RelevanceFrame F) (k : ℕ) :
    ExistsWinsFrameGame ℱ k ↔
      ∀ a : F, ∃ (N₀ : FrameNetwork ℱ) (x y : N₀.nodes),
        N₀.label x y = a ∧ ExistsWinsFrameGameNat ℱ k N₀ :=
  Iff.rfl

/-- Characterization of $\exists$ winning the $\omega$-round frame game $G(\mathcal{F})$. -/
theorem existsWinsFrameGame_top_iff {F : Type u} (ℱ : RelevanceFrame F) :
    ExistsWinsFrameGame ℱ ⊤ ↔
      ∀ a : F, ∃ (N₀ : FrameNetwork ℱ) (x y : N₀.nodes),
        N₀.label x y = a ∧ ExistsWinsFrameGameInf ℱ N₀ :=
  Iff.rfl

/-- `ExistsWinsFrameGameInf` is preserved downward along prenetwork embeddings. -/
theorem ExistsWinsFrameGameInf.of_prenetworkHom {F : Type u} {ℱ : RelevanceFrame F}
    {N₁ N₂ : FrameNetwork ℱ} (h₂ : ExistsWinsFrameGameInf ℱ N₂)
    (ι : FrameNetwork.PrenetworkHom N₁ N₂) : ExistsWinsFrameGameInf ℱ N₁ := by
  obtain ⟨P, hPN₂, hStep⟩ := h₂
  refine ⟨fun M ↦ ∃ M₂, Nonempty (FrameNetwork.PrenetworkHom M M₂) ∧ P M₂, ⟨N₂, ⟨ι⟩, hPN₂⟩, ?_⟩
  rintro M ⟨M₂, ⟨f⟩, hPM₂⟩
  obtain ⟨hCons₂, hMove₂⟩ := hStep M₂ hPM₂
  refine ⟨hCons₂.of_prenetworkHom f, fun x y a b hRMin ↦ ?_⟩
  rw [f.map_label x y] at hRMin
  obtain ⟨M₂', g, z, hxz, hzy, hPM₂'⟩ := hMove₂ (f x) (f y) a b hRMin
  exact ⟨M₂', g.comp f, z, hxz, hzy, M₂', ⟨FrameNetwork.PrenetworkHom.id M₂'⟩, hPM₂'⟩

/-- Pebble bound predicate on a subnetwork `N'` for pebble count `m : WithTop ℕ`:
for finite `m = (k : ℕ)`, `N'.nodes` is finite with cardinality `< k`; for `m = ⊤`, no
cardinality restriction is imposed. -/
def WithinPebbleBound {F : Type u} {ℱ : RelevanceFrame F}
    (m : WithTop ℕ) (N' : FrameNetwork ℱ) : Prop :=
  match m with
  | (k : ℕ) => ∃ (_ : Fintype N'.nodes), Fintype.card N'.nodes < k
  | ⊤ => True

/-- Finite-pebble characterization of `WithinPebbleBound`. -/
@[simp]
theorem withinPebbleBound_coe_iff {F : Type u} {ℱ : RelevanceFrame F}
    (k : ℕ) (N' : FrameNetwork ℱ) :
    WithinPebbleBound (k : WithTop ℕ) N' ↔
      ∃ (_ : Fintype N'.nodes), Fintype.card N'.nodes < k :=
  Iff.rfl

/-- Unbounded-pebble characterization of `WithinPebbleBound` at `⊤`. -/
@[simp]
theorem withinPebbleBound_top_iff {F : Type u} {ℱ : RelevanceFrame F}
    (N' : FrameNetwork ℱ) :
    WithinPebbleBound (⊤ : WithTop ℕ) N' ↔ True :=
  Iff.rfl

/-- Increasing the pebble budget `m` relaxes `WithinPebbleBound`. -/
theorem WithinPebbleBound.mono {F : Type u} {ℱ : RelevanceFrame F}
    {m₁ m₂ : WithTop ℕ} (hm : m₁ ≤ m₂) {N' : FrameNetwork ℱ}
    (h : WithinPebbleBound m₁ N') : WithinPebbleBound m₂ N' := by
  cases m₁ with
  | top =>
    have hmTop : m₂ = ⊤ := top_le_iff.mp hm
    subst hmTop
    trivial
  | coe k₁ =>
    cases m₂ with
    | top => trivial
    | coe k₂ =>
      obtain ⟨instFin, hCard⟩ := h
      exact ⟨instFin, lt_of_lt_of_le hCard (WithTop.coe_le_coe.mp hm)⟩

/-- A network satisfying `WithinPebbleBound 2` has at most one node (`Subsingleton`). -/
theorem WithinPebbleBound.subsingleton_of_le_two {F : Type u} {ℱ : RelevanceFrame F}
    {N' : FrameNetwork ℱ} (h : WithinPebbleBound 2 N') : Subsingleton N'.nodes := by
  obtain ⟨instFin, hCard⟩ := h
  exact Fintype.card_le_one_iff_subsingleton.mp (Nat.lt_succ_iff.mp hCard)

/-- Single-step condition for $\exists$ in the $m$-pebble frame game $G^m(\mathcal{F})$ from
network `M` into continuation predicate `P`. -/
def PebbleFrameGameStep {F : Type u} (ℱ : RelevanceFrame F) (m : WithTop ℕ)
    (P : FrameNetwork ℱ → Prop) (M : FrameNetwork ℱ) : Prop :=
  M.IsConsistent ∧
    ∀ (N' : FrameNetwork ℱ), FrameNetwork.PrenetworkHom N' M →
      WithinPebbleBound m N' →
      ∀ (x y : N'.nodes) (a b : F), ℱ.RMin (N'.label x y) a b →
        ∃ (M' : FrameNetwork ℱ) (f : FrameNetwork.PrenetworkHom N' M') (z : M'.nodes),
          M'.label (f x) z = a ∧ M'.label z (f y) = b ∧ P M'

/-- Definitional characterization of `PebbleFrameGameStep`. -/
theorem pebbleFrameGameStep_iff {F : Type u} (ℱ : RelevanceFrame F) (m : WithTop ℕ)
    (P : FrameNetwork ℱ → Prop) (M : FrameNetwork ℱ) :
    PebbleFrameGameStep ℱ m P M ↔
      M.IsConsistent ∧
        ∀ (N' : FrameNetwork ℱ), FrameNetwork.PrenetworkHom N' M →
          WithinPebbleBound m N' →
          ∀ (x y : N'.nodes) (a b : F), ℱ.RMin (N'.label x y) a b →
            ∃ (M' : FrameNetwork ℱ) (f : FrameNetwork.PrenetworkHom N' M') (z : M'.nodes),
              M'.label (f x) z = a ∧ M'.label z (f y) = b ∧ P M' :=
  Iff.rfl

/-- Finite-round continuation winning predicate for $\exists$ over $k < \omega$ remaining moves
in $G^m(\mathcal{F})$. -/
def ExistsWinsPebbleFrameGameNat {F : Type u} (ℱ : RelevanceFrame F) (m : WithTop ℕ) :
    ℕ → FrameNetwork ℱ → Prop
  | 0, N => N.IsConsistent
  | k + 1, N => PebbleFrameGameStep ℱ m (ExistsWinsPebbleFrameGameNat ℱ m k) N

/-- Zero-step base equation for `ExistsWinsPebbleFrameGameNat`. -/
@[simp]
theorem existsWinsPebbleFrameGameNat_zero {F : Type u} (ℱ : RelevanceFrame F)
    (m : WithTop ℕ) (N : FrameNetwork ℱ) :
    ExistsWinsPebbleFrameGameNat ℱ m 0 N ↔ N.IsConsistent :=
  Iff.rfl

/-- Successor-step equation for `ExistsWinsPebbleFrameGameNat`. -/
@[simp]
theorem existsWinsPebbleFrameGameNat_succ {F : Type u} (ℱ : RelevanceFrame F)
    (m : WithTop ℕ) (k : ℕ) (N : FrameNetwork ℱ) :
    ExistsWinsPebbleFrameGameNat ℱ m (k + 1) N ↔
      PebbleFrameGameStep ℱ m (ExistsWinsPebbleFrameGameNat ℱ m k) N :=
  Iff.rfl

/-- Coinductive $\omega$-round continuation winning predicate for $\exists$ in $G^m(\mathcal{F})$.
-/
def ExistsWinsPebbleFrameGameInf {F : Type u} (ℱ : RelevanceFrame F) (m : WithTop ℕ)
    (N : FrameNetwork ℱ) : Prop :=
  ∃ P : FrameNetwork ℱ → Prop, P N ∧ ∀ M : FrameNetwork ℱ, P M → PebbleFrameGameStep ℱ m P M

/-- Definitional characterization of `ExistsWinsPebbleFrameGameInf`. -/
theorem existsWinsPebbleFrameGameInf_iff {F : Type u} (ℱ : RelevanceFrame F)
    (m : WithTop ℕ) (N : FrameNetwork ℱ) :
    ExistsWinsPebbleFrameGameInf ℱ m N ↔
      ∃ P : FrameNetwork ℱ → Prop,
        P N ∧ ∀ M : FrameNetwork ℱ, P M → PebbleFrameGameStep ℱ m P M :=
  Iff.rfl

/-- Continuation winning predicate for $\exists$ over $n \le \omega$ remaining moves in
$G^m(\mathcal{F})$. -/
def ExistsWinsPebbleFrameGameFrom {F : Type u} (ℱ : RelevanceFrame F) (m : WithTop ℕ) :
    WithTop ℕ → FrameNetwork ℱ → Prop
  | (k : ℕ), N => ExistsWinsPebbleFrameGameNat ℱ m k N
  | ⊤, N => ExistsWinsPebbleFrameGameInf ℱ m N

/-- Finite-horizon equation for `ExistsWinsPebbleFrameGameFrom`. -/
@[simp]
theorem existsWinsPebbleFrameGameFrom_coe {F : Type u} (ℱ : RelevanceFrame F)
    (m : WithTop ℕ) (k : ℕ) (N : FrameNetwork ℱ) :
    ExistsWinsPebbleFrameGameFrom ℱ m k N ↔ ExistsWinsPebbleFrameGameNat ℱ m k N :=
  Iff.rfl

/-- Infinite-horizon equation for `ExistsWinsPebbleFrameGameFrom`. -/
@[simp]
theorem existsWinsPebbleFrameGameFrom_top {F : Type u} (ℱ : RelevanceFrame F)
    (m : WithTop ℕ) (N : FrameNetwork ℱ) :
    ExistsWinsPebbleFrameGameFrom ℱ m ⊤ N ↔ ExistsWinsPebbleFrameGameInf ℱ m N :=
  Iff.rfl

/-- $\exists$ has a winning strategy in the $n$-round $m$-pebble frame game ($n \le \omega$) on
$\mathcal{F}$. -/
def ExistsWinsPebbleFrameGame {F : Type u} (ℱ : RelevanceFrame F) (m n : WithTop ℕ) : Prop :=
  ∀ a : F, ∃ (N₀ : FrameNetwork ℱ) (x y : N₀.nodes),
    N₀.label x y = a ∧ ExistsWinsPebbleFrameGameFrom ℱ m n N₀

/-- Definitional characterization of `ExistsWinsPebbleFrameGame`. -/
theorem existsWinsPebbleFrameGame_iff {F : Type u} (ℱ : RelevanceFrame F) (m n : WithTop ℕ) :
    ExistsWinsPebbleFrameGame ℱ m n ↔
      ∀ a : F, ∃ (N₀ : FrameNetwork ℱ) (x y : N₀.nodes),
        N₀.label x y = a ∧ ExistsWinsPebbleFrameGameFrom ℱ m n N₀ :=
  Iff.rfl

/-- Characterization of $\exists$ winning the $k$-round $m$-pebble frame game ($k < \omega$). -/
theorem existsWinsPebbleFrameGame_coe_iff {F : Type u} (ℱ : RelevanceFrame F)
    (m : WithTop ℕ) (k : ℕ) :
    ExistsWinsPebbleFrameGame ℱ m k ↔
      ∀ a : F, ∃ (N₀ : FrameNetwork ℱ) (x y : N₀.nodes),
        N₀.label x y = a ∧ ExistsWinsPebbleFrameGameNat ℱ m k N₀ :=
  Iff.rfl

/-- Characterization of $\exists$ winning the $\omega$-round $m$-pebble frame game
$G^m(\mathcal{F})$. -/
theorem existsWinsPebbleFrameGame_omega_iff {F : Type u} (ℱ : RelevanceFrame F)
    (m : WithTop ℕ) :
    ExistsWinsPebbleFrameGame ℱ m ⊤ ↔
      ∀ a : F, ∃ (N₀ : FrameNetwork ℱ) (x y : N₀.nodes),
        N₀.label x y = a ∧ ExistsWinsPebbleFrameGameInf ℱ m N₀ :=
  Iff.rfl

/-- At $m = \omega$ (`⊤`), `PebbleFrameGameStep` coincides with `FrameGameStep`. -/
theorem pebbleFrameGameStep_top_iff {F : Type u} (ℱ : RelevanceFrame F)
    (P : FrameNetwork ℱ → Prop) (M : FrameNetwork ℱ) :
    PebbleFrameGameStep ℱ ⊤ P M ↔ FrameGameStep ℱ P M := by
  refine ⟨fun ⟨hCons, hStep⟩ ↦ ⟨hCons, fun x y a b hRMin ↦
      hStep M (FrameNetwork.PrenetworkHom.id M) trivial x y a b hRMin⟩,
    fun ⟨hCons, hStep⟩ ↦ ⟨hCons, fun N' _ι _ x y a b hRMin ↦ ?_⟩⟩
  rw [_ι.map_label x y] at hRMin
  obtain ⟨M', f, z, hxz, hzy, hPM'⟩ := hStep (_ι x) (_ι y) a b hRMin
  exact ⟨M', f.comp _ι, z, hxz, hzy, hPM'⟩

/-- At $m = \omega$ (`⊤`), finite-round pebble game winning coincides with
`ExistsWinsFrameGameNat`. -/
theorem existsWinsPebbleFrameGameNat_top_iff {F : Type u} (ℱ : RelevanceFrame F)
    (k : ℕ) (N : FrameNetwork ℱ) :
    ExistsWinsPebbleFrameGameNat ℱ ⊤ k N ↔ ExistsWinsFrameGameNat ℱ k N := by
  induction k generalizing N with
  | zero => exact Iff.rfl
  | succ k ih =>
    simp only [ExistsWinsPebbleFrameGameNat, ExistsWinsFrameGameNat, pebbleFrameGameStep_top_iff]
    refine ⟨fun ⟨hCons, hStep⟩ ↦ ⟨hCons, fun x y a b hRMin ↦ ?_⟩,
      fun ⟨hCons, hStep⟩ ↦ ⟨hCons, fun x y a b hRMin ↦ ?_⟩⟩
    · obtain ⟨M', f, z, hxz, hzy, hW⟩ := hStep x y a b hRMin
      exact ⟨M', f, z, hxz, hzy, (ih M').mp hW⟩
    · obtain ⟨M', f, z, hxz, hzy, hW⟩ := hStep x y a b hRMin
      exact ⟨M', f, z, hxz, hzy, (ih M').mpr hW⟩

/-- At $m = \omega$ (`⊤`), infinite-round pebble game winning coincides with
`ExistsWinsFrameGameInf`. -/
theorem existsWinsPebbleFrameGameInf_top_iff {F : Type u} (ℱ : RelevanceFrame F)
    (N : FrameNetwork ℱ) :
    ExistsWinsPebbleFrameGameInf ℱ ⊤ N ↔ ExistsWinsFrameGameInf ℱ N := by
  simp only [ExistsWinsPebbleFrameGameInf, ExistsWinsFrameGameInf, pebbleFrameGameStep_top_iff]

/-- Equivalence $G^\omega(\mathcal{F}) \iff G(\mathcal{F})$ (`main.tex:484`). -/
theorem existsWinsPebbleFrameGame_top_iff {F : Type u} (ℱ : RelevanceFrame F) (n : WithTop ℕ) :
    ExistsWinsPebbleFrameGame ℱ ⊤ n ↔ ExistsWinsFrameGame ℱ n := by
  cases n with
  | top =>
    simp only [ExistsWinsPebbleFrameGame, ExistsWinsFrameGame, ExistsWinsPebbleFrameGameFrom,
      ExistsWinsFrameGameFrom, existsWinsPebbleFrameGameInf_top_iff]
  | coe k =>
    simp only [ExistsWinsPebbleFrameGame, ExistsWinsFrameGame, ExistsWinsPebbleFrameGameFrom,
      ExistsWinsFrameGameFrom, existsWinsPebbleFrameGameNat_top_iff]

/-- Winning the $m_2$-pebble frame game implies winning the $m_1$-pebble frame game for
$m_1 \le m_2$. -/
theorem ExistsWinsPebbleFrameGame.mono_pebbles {F : Type u} {ℱ : RelevanceFrame F}
    {m₁ m₂ n : WithTop ℕ} (hm : m₁ ≤ m₂)
    (h : ExistsWinsPebbleFrameGame ℱ m₂ n) : ExistsWinsPebbleFrameGame ℱ m₁ n := by
  have hStepMono : ∀ (P : FrameNetwork ℱ → Prop) (M : FrameNetwork ℱ),
      PebbleFrameGameStep ℱ m₂ P M → PebbleFrameGameStep ℱ m₁ P M :=
    fun _ _ ⟨hCons, hS⟩ ↦ ⟨hCons, fun N' ι hB ↦ hS N' ι (hB.mono hm)⟩
  cases n with
  | top =>
    intro a
    obtain ⟨N₀, x, y, hxy, P, hPN₀, hP⟩ := h a
    exact ⟨N₀, x, y, hxy, P, hPN₀, fun M hPM ↦ hStepMono P M (hP M hPM)⟩
  | coe k =>
    have hNat : ∀ (j : ℕ) (N : FrameNetwork ℱ),
        ExistsWinsPebbleFrameGameNat ℱ m₂ j N → ExistsWinsPebbleFrameGameNat ℱ m₁ j N := by
      intro j
      induction j with
      | zero =>
        intro _ h0
        exact h0
      | succ j ih =>
        intro N ⟨hCons, hS⟩
        refine ⟨hCons, fun N' ι hB x y a b hRMin ↦ ?_⟩
        obtain ⟨M', f, z, hxz, hzy, hW⟩ := hS N' ι (hB.mono hm) x y a b hRMin
        exact ⟨M', f, z, hxz, hzy, ih M' hW⟩
    intro a
    obtain ⟨N₀, x, y, hxy, hW⟩ := h a
    exact ⟨N₀, x, y, hxy, hNat k N₀ hW⟩

/-- Class $\mathsf{wkRA}_m$ ($2 \le m \le \omega$) of bounded cyclic involutive unital
$d\ell$-magmas $\mathcal{A}$ for which $\exists$ has a winning strategy in the $\omega$-round
$m$-pebble frame game $G^m(\mathcal{F}(\mathcal{A}))$ (`main.tex:489`). -/
class InWkRA (m : WithTop ℕ) (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] : Prop where
  /-- $\exists$ has a winning strategy in $G^m(\mathcal{F}(\mathcal{A}))$. -/
  exists_wins : ExistsWinsPebbleFrameGame (primeFilterFrame A) m ⊤

/-- Characterization of membership in $\mathsf{wkRA}_m$. -/
theorem inWkRA_iff (m : WithTop ℕ) (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    InWkRA m A ↔ ExistsWinsPebbleFrameGame (primeFilterFrame A) m ⊤ :=
  ⟨fun h ↦ h.exists_wins, fun h ↦ ⟨h⟩⟩

/-- The class $\mathsf{wkRA} = \mathsf{wkRA}_4$ of abstract weakening relation algebras
(`main.tex:492`). -/
abbrev InWkRA4 (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] : Prop := InWkRA 4 A

/-- Monotonicity chain $\mathsf{wkRA}_{m_2} \subseteq \mathsf{wkRA}_{m_1}$ for $m_1 \le m_2$,
yielding $\mathsf{wkRA}_\omega \subseteq \dots \subseteq \mathsf{wkRA}_4 \subseteq \mathsf{wkRA}_3
\subseteq \mathsf{wkRA}_2$ (`main.tex:499`). -/
theorem inWkRA_antitone {m₁ m₂ : WithTop ℕ} (hm : m₁ ≤ m₂)
    (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] [h : InWkRA m₂ A] : InWkRA m₁ A :=
  ⟨h.exists_wins.mono_pebbles hm⟩

/-- Equivalence of `InWkRA ⊤ A` (`wkRA_ω`) with `ExistsWinsFrameGame (primeFilterFrame A) ⊤`. -/
theorem inWkRA_top_iff (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    InWkRA ⊤ A ↔ ExistsWinsFrameGame (primeFilterFrame A) ⊤ :=
  ⟨fun h ↦ (existsWinsPebbleFrameGame_top_iff (primeFilterFrame A) ⊤).mp h.exists_wins,
    fun h ↦ ⟨(existsWinsPebbleFrameGame_top_iff (primeFilterFrame A) ⊤).mpr h⟩⟩

end FrameGames

end Papers.arxiv_2301_02213
