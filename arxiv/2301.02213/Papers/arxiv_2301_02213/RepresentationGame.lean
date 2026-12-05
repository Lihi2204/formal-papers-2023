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

public import Papers.arxiv_2301_02213.Defs

/-!
# Representation Games $\Gamma_n(\mathcal{A})$ and $\Gamma_\omega(\mathcal{A})$

Labelled networks, consistency, prenetwork embeddings, two-player representation games
$\Gamma_n(\mathcal{A})$ ($n \le \omega$) for bounded cyclic involutive unital distributive
lattice-ordered magmas, invariance under injective homomorphisms, and the forward direction of
Proposition 1 ($\mathcal{A} \in \mathsf{RwkRA} \implies \exists$ wins $\Gamma_\omega(\mathcal{A})$).
All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Network`, `Network.IsConsistent`, `Network.PrenetworkHom`, `Network.IsPrenetwork`,
  `Network.comap`: labelled networks over an algebra $\mathcal{A}$, consistency, prenetwork
  embeddings, and pullback along homomorphisms.
- `RepGameStep`, `ExistsWinsFromNat`, `ExistsWinsFromInf`, `ExistsWinsFrom`,
  `ExistsWinsRepGame`: finite-round and $\omega$-round winning strategy predicates for $\exists$ in
  $\Gamma_n(\mathcal{A})$.
- `ExistsWinsRepGame.of_injectiveHom_omega`, `ExistsWinsRepGame.of_injectiveHom_nat`: downward
  preservation of winning strategies along injective homomorphisms.
- `isRepresentable_imp_existsWinsRepGame_omega`: forward direction of Proposition 1
  (`prop:repgame`), showing that every representable algebra admits a winning strategy for
  $\exists$ in $\Gamma_\omega(\mathcal{A})$.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`, Section 2):
- `main.tex:130-144`: `Network`, `Network.IsConsistent`, `Network.isConsistent_iff_disjoint`,
  `Network.IsPrenetwork`, `Network.IsConsistent.of_prenetwork`.
- `main.tex:148-161`: `RepGameStep`, `ExistsWinsFromNat`, `ExistsWinsFromInf`, `ExistsWinsFrom`,
  `ExistsWinsRepGame`.
- `main.tex:163-169`: `isRepresentable_imp_existsWinsRepGame_omega` (forward direction of
  Proposition 1).

## Formalization notes

None.
-/

public section

universe u

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma

/-! ### Networks, Consistency, and Prenetworks -/

section Networks

/-- A *network* $\mathcal{N} = (N, \lambda)$ for a bounded cyclic involutive unital
$d\ell$-magma $\mathcal{A}$, with $1 \in \lambda(x, x)$ and $\top \in \lambda(x, y)$ for all
$x, y \in N$. -/
structure Network (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] : Type (u + 1) where
  /-- Underlying node set. -/
  nodes : Type u
  /-- Pairwise edge label set. -/
  label : nodes → nodes → Set A
  /-- Identity belongs to every diagonal label set. -/
  one_mem : ∀ x : nodes, (1 : A) ∈ label x x
  /-- Top belongs to every label set. -/
  top_mem : ∀ x y : nodes, (⊤ : A) ∈ label x y

namespace Network

variable {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]

/-- A network $\mathcal{N} = (N, \lambda)$ is *consistent* if $a \in \lambda(x, y)$ implies
${\sim} a \notin \lambda(y, x)$ for all $x, y \in N$ and $a \in A$. -/
def IsConsistent (N : Network A) : Prop :=
  ∀ x y : N.nodes, ∀ a : A, a ∈ N.label x y → ~a ∉ N.label y x

/-- Definitional characterization of `Network.IsConsistent`. -/
theorem isConsistent_iff (N : Network A) :
    N.IsConsistent ↔ ∀ x y : N.nodes, ∀ a : A, a ∈ N.label x y → ~a ∉ N.label y x :=
  Iff.rfl

/-- Equivalence of `Network.IsConsistent` with the disjointness form
$\lambda(x, y) \cap \{{\sim} a \mid a \in \lambda(y, x)\} = \emptyset$. -/
theorem isConsistent_iff_disjoint (N : Network A) :
    N.IsConsistent ↔
      ∀ x y : N.nodes, N.label x y ∩ {b : A | ∃ a ∈ N.label y x, ~a = b} = ∅ := by
  constructor
  · intro h x y
    ext b
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and, not_exists]
    rintro hb a ha rfl
    exact h y x a ha hb
  · intro h x y a ha hna
    have hemp := h y x
    rw [Set.eq_empty_iff_forall_notMem] at hemp
    exact hemp (~a) ⟨hna, ⟨a, ha, rfl⟩⟩

/-- An injective label-monotone embedding witnessing $\mathcal{N}_1 \subseteq \mathcal{N}_2$. -/
structure PrenetworkHom (N₁ N₂ : Network A) : Type u where
  /-- Map on nodes. -/
  toFun : N₁.nodes → N₂.nodes
  /-- Injectivity on nodes. -/
  injective : Function.Injective toFun
  /-- Inclusion of label sets. -/
  map_label : ∀ x y : N₁.nodes, N₁.label x y ⊆ N₂.label (toFun x) (toFun y)

instance {N₁ N₂ : Network A} : CoeFun (PrenetworkHom N₁ N₂) (fun _ ↦ N₁.nodes → N₂.nodes) where
  coe := PrenetworkHom.toFun

/-- Identity prenetwork embedding. -/
@[expose] def PrenetworkHom.id (N : Network A) : PrenetworkHom N N where
  toFun (x : N.nodes) := x
  injective := Function.injective_id
  map_label _ _ := Set.Subset.rfl

/-- Application of `PrenetworkHom.id`. -/
@[simp]
theorem PrenetworkHom.id_apply (N : Network A) (x : N.nodes) : PrenetworkHom.id N x = x := rfl

/-- Composition of prenetwork embeddings. -/
@[expose] def PrenetworkHom.comp {N₁ N₂ N₃ : Network A}
    (g : PrenetworkHom N₂ N₃) (f : PrenetworkHom N₁ N₂) : PrenetworkHom N₁ N₃ where
  toFun x := g (f x)
  injective := g.injective.comp f.injective
  map_label x y := (f.map_label x y).trans (g.map_label (f x) (f y))

/-- Application of `PrenetworkHom.comp`. -/
@[simp]
theorem PrenetworkHom.comp_apply {N₁ N₂ N₃ : Network A}
    (g : PrenetworkHom N₂ N₃) (f : PrenetworkHom N₁ N₂) (x : N₁.nodes) :
    g.comp f x = g (f x) := rfl

/-- $\mathcal{N}_1$ is a *prenetwork* of $\mathcal{N}_2$ ($\mathcal{N}_1 \subseteq \mathcal{N}_2$).
-/
def IsPrenetwork (N₁ N₂ : Network A) : Prop := Nonempty (PrenetworkHom N₁ N₂)

/-- Definitional characterization of `Network.IsPrenetwork`. -/
theorem isPrenetwork_iff (N₁ N₂ : Network A) :
    N₁.IsPrenetwork N₂ ↔ Nonempty (PrenetworkHom N₁ N₂) :=
  Iff.rfl

/-- Reflexivity of the prenetwork relation. -/
theorem IsPrenetwork.refl (N : Network A) : N.IsPrenetwork N := ⟨PrenetworkHom.id N⟩

/-- Transitivity of the prenetwork relation. -/
theorem IsPrenetwork.trans {N₁ N₂ N₃ : Network A}
    (h₁ : N₁.IsPrenetwork N₂) (h₂ : N₂.IsPrenetwork N₃) : N₁.IsPrenetwork N₃ := by
  obtain ⟨f⟩ := h₁
  obtain ⟨g⟩ := h₂
  exact ⟨g.comp f⟩

/-- Consistency is inherited downward by prenetwork embeddings. -/
theorem IsConsistent.of_prenetworkHom {N₁ N₂ : Network A}
    (h₂ : N₂.IsConsistent) (f : PrenetworkHom N₁ N₂) : N₁.IsConsistent :=
  fun x y a ha hna ↦ h₂ (f x) (f y) a (f.map_label x y ha) (f.map_label y x hna)

/-- Consistency is inherited downward by prenetworks. -/
theorem IsConsistent.of_prenetwork {N₁ N₂ : Network A}
    (h₂ : N₂.IsConsistent) (hsub : N₁.IsPrenetwork N₂) : N₁.IsConsistent := by
  obtain ⟨f⟩ := hsub
  exact h₂.of_prenetworkHom f

/-- Pullback of a network along a homomorphism $f : \mathcal{B} \to \mathcal{A}$. -/
@[expose] def comap {B : Type u} [CyclicInvolutiveUnitalDLatticeMagma B]
    (f : Hom B A) (N : Network A) : Network B where
  nodes := N.nodes
  label x y := f ⁻¹' N.label x y
  one_mem x := by
    change f 1 ∈ N.label x x
    rw [f.map_one]
    exact N.one_mem x
  top_mem x y := by
    change f ⊤ ∈ N.label x y
    rw [f.map_top]
    exact N.top_mem x y

/-- Label membership characterization for `Network.comap`. -/
@[simp]
theorem mem_comap_label {B : Type u} [CyclicInvolutiveUnitalDLatticeMagma B]
    (f : Hom B A) (N : Network A) (x y : N.nodes) (b : B) :
    b ∈ (N.comap f).label x y ↔ f b ∈ N.label x y := Iff.rfl

/-- Consistency is preserved under network pullback along a homomorphism. -/
theorem IsConsistent.comap {B : Type u} [CyclicInvolutiveUnitalDLatticeMagma B]
    {f : Hom B A} {N : Network A} (hN : N.IsConsistent) : (N.comap f).IsConsistent := by
  intro x y b hb hnb
  have hnb' : f (~b) ∈ N.label y x := hnb
  rw [f.map_tilde] at hnb'
  exact hN x y (f b) hb hnb'

end Network

end Networks

/-! ### Representation Games $\Gamma_n(\mathcal{A})$ and $\Gamma_\omega(\mathcal{A})$ -/

section RepresentationGames

/-- Single-round step condition for $\exists$ in the representation game from network `M` into
continuation predicate `P`. -/
def RepGameStep {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (P : Network A → Prop) (M : Network A) : Prop :=
  M.IsConsistent ∧
    (∀ (x y : M.nodes) (a b c : A), a ∈ M.label x y → a ≤ b ⊔ c →
      ∃ (M' : Network A) (f : Network.PrenetworkHom M M'),
        (b ∈ M'.label (f x) (f y) ∨ c ∈ M'.label (f x) (f y)) ∧ P M') ∧
    (∀ (x y : M.nodes) (a b : A), b = ~a →
      ∃ (M' : Network A) (f : Network.PrenetworkHom M M'),
        (a ∈ M'.label (f x) (f y) ∨ b ∈ M'.label (f y) (f x)) ∧ P M') ∧
    (∀ (x y z : M.nodes) (a b : A), a ∈ M.label x y → b ∈ M.label y z →
      ∃ (M' : Network A) (f : Network.PrenetworkHom M M'),
        a * b ∈ M'.label (f x) (f z) ∧ P M') ∧
    (∀ (x y : M.nodes) (a b c : A), a ∈ M.label x y → a = b * c →
      ∃ (M' : Network A) (f : Network.PrenetworkHom M M') (z : M'.nodes),
        b ∈ M'.label (f x) z ∧ c ∈ M'.label z (f y) ∧ P M')

/-- Definitional characterization of `RepGameStep`. -/
theorem repGameStep_iff {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (P : Network A → Prop) (M : Network A) :
    RepGameStep P M ↔
      M.IsConsistent ∧
        (∀ (x y : M.nodes) (a b c : A), a ∈ M.label x y → a ≤ b ⊔ c →
          ∃ (M' : Network A) (f : Network.PrenetworkHom M M'),
            (b ∈ M'.label (f x) (f y) ∨ c ∈ M'.label (f x) (f y)) ∧ P M') ∧
        (∀ (x y : M.nodes) (a b : A), b = ~a →
          ∃ (M' : Network A) (f : Network.PrenetworkHom M M'),
            (a ∈ M'.label (f x) (f y) ∨ b ∈ M'.label (f y) (f x)) ∧ P M') ∧
        (∀ (x y z : M.nodes) (a b : A), a ∈ M.label x y → b ∈ M.label y z →
          ∃ (M' : Network A) (f : Network.PrenetworkHom M M'),
            a * b ∈ M'.label (f x) (f z) ∧ P M') ∧
        (∀ (x y : M.nodes) (a b c : A), a ∈ M.label x y → a = b * c →
          ∃ (M' : Network A) (f : Network.PrenetworkHom M M') (z : M'.nodes),
            b ∈ M'.label (f x) z ∧ c ∈ M'.label z (f y) ∧ P M') :=
  Iff.rfl

/-- Continuation winning predicate for $\exists$ over $k < \omega$ remaining moves starting from
network `N`. -/
def ExistsWinsFromNat (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    ℕ → Network A → Prop
  | 0, N => N.IsConsistent
  | k + 1, N => RepGameStep (ExistsWinsFromNat A k) N

/-- Zero-step base equation for `ExistsWinsFromNat`. -/
@[simp]
theorem existsWinsFromNat_zero {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (N : Network A) : ExistsWinsFromNat A 0 N ↔ N.IsConsistent :=
  Iff.rfl

/-- Successor-step equation for `ExistsWinsFromNat`. -/
@[simp]
theorem existsWinsFromNat_succ {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (k : ℕ) (N : Network A) :
    ExistsWinsFromNat A (k + 1) N ↔ RepGameStep (ExistsWinsFromNat A k) N :=
  Iff.rfl

/-- Coinductive continuation winning predicate for $\exists$ over $\omega$ remaining moves
starting from network `N`. -/
def ExistsWinsFromInf (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A]
    (N : Network A) : Prop :=
  ∃ P : Network A → Prop, P N ∧ ∀ M : Network A, P M → RepGameStep P M

/-- Definitional characterization of `ExistsWinsFromInf`. -/
theorem existsWinsFromInf_iff {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (N : Network A) :
    ExistsWinsFromInf A N ↔
      ∃ P : Network A → Prop, P N ∧ ∀ M : Network A, P M → RepGameStep P M :=
  Iff.rfl

/-- Continuation winning predicate for $\exists$ over $n \le \omega$ remaining moves starting
from network `N`. -/
def ExistsWinsFrom (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    WithTop ℕ → Network A → Prop
  | (k : ℕ), N => ExistsWinsFromNat A k N
  | ⊤, N => ExistsWinsFromInf A N

/-- Finite-horizon equation for `ExistsWinsFrom`. -/
@[simp]
theorem existsWinsFrom_nat {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (k : ℕ) (N : Network A) : ExistsWinsFrom A k N ↔ ExistsWinsFromNat A k N :=
  Iff.rfl

/-- Infinite-horizon equation for `ExistsWinsFrom`. -/
@[simp]
theorem existsWinsFrom_top {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (N : Network A) : ExistsWinsFrom A ⊤ N ↔ ExistsWinsFromInf A N :=
  Iff.rfl

/-- $\exists$ has a winning strategy in the $n$-round representation game $\Gamma_n(\mathcal{A})$
for $n \le \omega$. -/
def ExistsWinsRepGame (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A]
    (n : WithTop ℕ) : Prop :=
  ∀ a b : A, ¬(a ≤ b) →
    ∃ (N₀ : Network A) (x y : N₀.nodes),
      a ∈ N₀.label x y ∧ ~b ∈ N₀.label y x ∧ ExistsWinsFrom A n N₀

/-- Definitional characterization of `ExistsWinsRepGame`. -/
theorem existsWinsRepGame_iff {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (n : WithTop ℕ) :
    ExistsWinsRepGame A n ↔
      ∀ a b : A, ¬(a ≤ b) →
        ∃ (N₀ : Network A) (x y : N₀.nodes),
          a ∈ N₀.label x y ∧ ~b ∈ N₀.label y x ∧ ExistsWinsFrom A n N₀ :=
  Iff.rfl

section GameLemmas

variable {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]

/-- Any network from which $\exists$ wins in $k$ moves is consistent. -/
theorem ExistsWinsFromNat.isConsistent {k : ℕ} {N : Network A}
    (h : ExistsWinsFromNat A k N) : N.IsConsistent := by
  cases k with
  | zero => exact h
  | succ _ => exact h.1

/-- Any network from which $\exists$ wins in $\omega$ moves is consistent. -/
theorem ExistsWinsFromInf.isConsistent {N : Network A}
    (h : ExistsWinsFromInf A N) : N.IsConsistent := by
  obtain ⟨P, hPN, hStep⟩ := h
  exact (hStep N hPN).1

/-- Downward preservation of $k$-round continuation strategies along prenetwork embeddings. -/
theorem ExistsWinsFromNat.of_prenetworkHom {k : ℕ} {N₁ N₂ : Network A}
    (h₂ : ExistsWinsFromNat A k N₂) (f : Network.PrenetworkHom N₁ N₂) :
    ExistsWinsFromNat A k N₁ := by
  induction k generalizing N₁ N₂ with
  | zero => exact Network.IsConsistent.of_prenetworkHom h₂ f
  | succ _ _ =>
    refine ⟨h₂.1.of_prenetworkHom f, ?_, ?_, ?_, ?_⟩
    · intro x y a b c ha hle
      obtain ⟨M', g, hbc, hW⟩ := h₂.2.1 (f x) (f y) a b c (f.map_label x y ha) hle
      exact ⟨M', g.comp f, hbc, hW⟩
    · intro x y a b hb
      obtain ⟨M', g, hab, hW⟩ := h₂.2.2.1 (f x) (f y) a b hb
      exact ⟨M', g.comp f, hab, hW⟩
    · intro x y z a b ha hb
      obtain ⟨M', g, hab, hW⟩ :=
        h₂.2.2.2.1 (f x) (f y) (f z) a b (f.map_label x y ha) (f.map_label y z hb)
      exact ⟨M', g.comp f, hab, hW⟩
    · intro x y a b c ha heq
      obtain ⟨M', g, z, hb, hc, hW⟩ := h₂.2.2.2.2 (f x) (f y) a b c (f.map_label x y ha) heq
      exact ⟨M', g.comp f, z, hb, hc, hW⟩

/-- An $\omega$-round winning strategy restricts to a $k$-round winning strategy for every
$k < \omega$. -/
theorem ExistsWinsFromNat.of_inf (k : ℕ) {N : Network A}
    (h : ExistsWinsFromInf A N) : ExistsWinsFromNat A k N := by
  induction k generalizing N with
  | zero => exact h.isConsistent
  | succ k ih =>
    obtain ⟨P, hPN, hStep⟩ := h
    have hN := hStep N hPN
    refine ⟨hN.1, ?_, ?_, ?_, ?_⟩
    · intro x y a b c ha hle
      obtain ⟨M', f, hbc, hPM'⟩ := hN.2.1 x y a b c ha hle
      exact ⟨M', f, hbc, ih ⟨P, hPM', hStep⟩⟩
    · intro x y a b hb
      obtain ⟨M', f, hab, hPM'⟩ := hN.2.2.1 x y a b hb
      exact ⟨M', f, hab, ih ⟨P, hPM', hStep⟩⟩
    · intro x y z a b ha hb
      obtain ⟨M', f, hab, hPM'⟩ := hN.2.2.2.1 x y z a b ha hb
      exact ⟨M', f, hab, ih ⟨P, hPM', hStep⟩⟩
    · intro x y a b c ha heq
      obtain ⟨M', f, z, hb, hc, hPM'⟩ := hN.2.2.2.2 x y a b c ha heq
      exact ⟨M', f, z, hb, hc, ih ⟨P, hPM', hStep⟩⟩

/-- An $\omega$-round winning strategy in $\Gamma_\omega(\mathcal{A})$ restricts to a $k$-round
winning strategy in $\Gamma_k(\mathcal{A})$ for every $k < \omega$. -/
theorem ExistsWinsRepGame.of_inf (k : ℕ) (h : ExistsWinsRepGame A ⊤) : ExistsWinsRepGame A k := by
  intro a b hab
  obtain ⟨N₀, x, y, ha, hnb, hInf⟩ := h a b hab
  exact ⟨N₀, x, y, ha, hnb, ExistsWinsFromNat.of_inf k hInf⟩

private theorem Hom.le_iff_of_injective {B : Type u} [CyclicInvolutiveUnitalDLatticeMagma B]
    {f : Hom B A} (hf : Function.Injective f) {b₁ b₂ : B} : f b₁ ≤ f b₂ ↔ b₁ ≤ b₂ := by
  refine ⟨fun h ↦ sup_eq_right.mp (hf ?_), fun h ↦ f.monotone h⟩
  rw [f.map_sup]
  exact sup_of_le_right h

private def Network.PrenetworkHom.comap {B : Type u} [CyclicInvolutiveUnitalDLatticeMagma B]
    (f : Hom B A) {N₁ N₂ : Network A} (g : Network.PrenetworkHom N₁ N₂) :
    Network.PrenetworkHom (N₁.comap f) (N₂.comap f) where
  toFun := g.toFun
  injective := g.injective
  map_label x y _ hb := g.map_label x y hb

private theorem RepGameStep.comap {B : Type u} [CyclicInvolutiveUnitalDLatticeMagma B]
    (f : Hom B A) {P : Network A → Prop} {N : Network A} (hN : RepGameStep P N) :
    RepGameStep (fun M ↦ ∃ N' : Network A, P N' ∧ M = N'.comap f) (N.comap f) := by
  refine ⟨hN.1.comap, ?_, ?_, ?_, ?_⟩
  · intro x y a b c ha hle
    obtain ⟨N', g, hbc, hPN'⟩ :=
      hN.2.1 x y (f a) (f b) (f c) ha (by rw [← f.map_sup]; exact f.monotone hle)
    exact ⟨N'.comap f, g.comap f, hbc, ⟨N', hPN', rfl⟩⟩
  · intro x y a b hbEq
    obtain ⟨N', g, hab, hPN'⟩ := hN.2.2.1 x y (f a) (f b) (by rw [hbEq, f.map_tilde])
    exact ⟨N'.comap f, g.comap f, hab, ⟨N', hPN', rfl⟩⟩
  · intro x y z a b ha hb'
    obtain ⟨N', g, hab, hPN'⟩ := hN.2.2.2.1 x y z (f a) (f b) ha hb'
    refine ⟨N'.comap f, g.comap f, ?_, ⟨N', hPN', rfl⟩⟩
    change f (a * b) ∈ N'.label (g x) (g z)
    rwa [f.map_mul]
  · intro x y a b c ha heq
    obtain ⟨N', g, z, hb', hc, hPN'⟩ :=
      hN.2.2.2.2 x y (f a) (f b) (f c) ha (by rw [heq, f.map_mul])
    exact ⟨N'.comap f, g.comap f, z, hb', hc, ⟨N', hPN', rfl⟩⟩

/-- Downward preservation of $\omega$-round strategies along an injective homomorphism. -/
theorem ExistsWinsRepGame.of_injectiveHom_omega {B : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma B]
    (f : Hom B A) (hf : Function.Injective f) (hA : ExistsWinsRepGame A ⊤) :
    ExistsWinsRepGame B ⊤ := by
  intro b₁ b₂ hb
  obtain ⟨N₀, x₀, y₀, ha₀, hb₀, P, hPN₀, hStep⟩ :=
    hA (f b₁) (f b₂) (fun h ↦ hb ((Hom.le_iff_of_injective hf).mp h))
  refine ⟨N₀.comap f, x₀, y₀, ha₀, ?_, ⟨fun M ↦ ∃ N, P N ∧ M = N.comap f, ⟨N₀, hPN₀, rfl⟩, ?_⟩⟩
  · change f (~b₂) ∈ N₀.label y₀ x₀
    rwa [f.map_tilde]
  · rintro _ ⟨N, hPN, rfl⟩
    exact (hStep N hPN).comap f

/-- Downward preservation of $k$-round strategies along an injective homomorphism. -/
theorem ExistsWinsRepGame.of_injectiveHom_nat {B : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma B]
    (f : Hom B A) (hf : Function.Injective f) {k : ℕ} (hA : ExistsWinsRepGame A k) :
    ExistsWinsRepGame B k := by
  have hFrom : ∀ (m : ℕ) (N : Network A),
      ExistsWinsFromNat A m N → ExistsWinsFromNat B m (N.comap f) := by
    intro m
    induction m with
    | zero => exact fun _ h ↦ h.comap
    | succ m ih =>
      intro N hN
      obtain ⟨h1, h2, h3, h4, h5⟩ := hN.comap f
      refine ⟨h1, ?_, ?_, ?_, ?_⟩
      · intro x y a b c ha hle
        obtain ⟨M', g, hbc, N', hW, rfl⟩ := h2 x y a b c ha hle
        exact ⟨_, g, hbc, ih N' hW⟩
      · intro x y a b hb
        obtain ⟨M', g, hab, N', hW, rfl⟩ := h3 x y a b hb
        exact ⟨_, g, hab, ih N' hW⟩
      · intro x y z a b ha hb
        obtain ⟨M', g, hab, N', hW, rfl⟩ := h4 x y z a b ha hb
        exact ⟨_, g, hab, ih N' hW⟩
      · intro x y a b c ha heq
        obtain ⟨M', g, z, hb, hc, N', hW, rfl⟩ := h5 x y a b c ha heq
        exact ⟨_, g, z, hb, hc, ih N' hW⟩
  intro b₁ b₂ hb
  obtain ⟨N₀, x₀, y₀, ha₀, hb₀, hW₀⟩ :=
    hA (f b₁) (f b₂) (fun h ↦ hb ((Hom.le_iff_of_injective hf).mp h))
  refine ⟨N₀.comap f, x₀, y₀, ha₀, ?_, hFrom k N₀ hW₀⟩
  change f (~b₂) ∈ N₀.label y₀ x₀
  rwa [f.map_tilde]

end GameLemmas

end RepresentationGames

/-! ### Forward Direction of Proposition 1 (`prop:repgame`) -/

section ForwardRepGame

variable {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]

/-- Forward direction of Proposition 1 (`prop:repgame`): if $\mathcal{A}$ is representable,
then $\exists$ has a winning strategy for $\Gamma_\omega(\mathcal{A})$. -/
theorem isRepresentable_imp_existsWinsRepGame_omega
    (hRep : IsRepresentable A) : ExistsWinsRepGame A ⊤ := by
  obtain ⟨X, _, h, hh⟩ := hRep
  intro a b hab
  have hnotle : ¬(h a ≤ h b) := fun hle ↦
    hab (sup_eq_right.mp (hh.injective (by rw [h.map_sup]; exact sup_of_le_right hle)))
  obtain ⟨⟨x₀, y₀⟩, hxa, hxb⟩ := Set.not_subset.mp hnotle
  let N₀ : Network A :=
    { nodes := {z : X // (x₀, z) ∈ h ⊤}
      label := fun z w ↦ {c : A | (z.1, w.1) ∈ h c}
      one_mem := fun z ↦ by
        change (z.1, z.1) ∈ h 1
        rw [h.map_one, WeakeningRel.mem_one]
      top_mem := fun z w ↦ hh.top_equivalence.trans (hh.top_equivalence.symm z.2) w.2 }
  refine ⟨N₀, ⟨x₀, hh.top_equivalence.refl x₀⟩, ⟨y₀, h.monotone le_top hxa⟩, hxa, ?_, ?_⟩
  · change (y₀, x₀) ∈ h (~b)
    rw [h.map_tilde, WeakeningRel.mem_tilde]
    exact hxb
  · refine ⟨fun M ↦ M = N₀, rfl, ?_⟩
    rintro M rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y c hc hnc
      have hnc' : (y.1, x.1) ∈ h (~c) := hnc
      rw [h.map_tilde, WeakeningRel.mem_tilde] at hnc'
      exact hnc' hc
    · intro x y c d e hc hle
      have hmem : (x.1, y.1) ∈ h (d ⊔ e) := h.monotone hle hc
      rw [h.map_sup, WeakeningRel.mem_sup] at hmem
      exact ⟨N₀, Network.PrenetworkHom.id N₀, hmem, rfl⟩
    · intro x y c d hd
      by_cases hxyc : (x.1, y.1) ∈ h c
      · exact ⟨N₀, Network.PrenetworkHom.id N₀, Or.inl hxyc, rfl⟩
      · refine ⟨N₀, Network.PrenetworkHom.id N₀, Or.inr ?_, rfl⟩
        change (y.1, x.1) ∈ h d
        rw [hd, h.map_tilde, WeakeningRel.mem_tilde]
        exact hxyc
    · intro x y z c d hc hd
      refine ⟨N₀, Network.PrenetworkHom.id N₀, ?_, rfl⟩
      change (x.1, z.1) ∈ h (c * d)
      rw [h.map_mul, WeakeningRel.mem_mul]
      exact ⟨y.1, hc, hd⟩
    · intro x y c d e hc heq
      have hmem : (x.1, y.1) ∈ h (d * e) := by rwa [← heq]
      rw [h.map_mul, WeakeningRel.mem_mul] at hmem
      obtain ⟨z, hxz, hzy⟩ := hmem
      exact ⟨N₀, Network.PrenetworkHom.id N₀,
        ⟨z, hh.top_equivalence.trans x.2 (h.monotone le_top hxz)⟩, hxz, hzy, rfl⟩

end ForwardRepGame

end Papers.arxiv_2301_02213
