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

public import Papers.arxiv_2301_02213.RepresentationGame

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic
import Mathlib.Order.KonigLemma

/-!
# Countable Completeness of the $\omega$-Round Representation Game

Subdirect weakening representability (`IsSubdirectWeakeningRep`), embedding of single-poset
representations (`IsRepresentable.toSubdirectWeakeningRep`), forward direction of Proposition 1
(`isSubdirectWeakeningRep_imp_existsWinsRepGame_omega`), and countable completeness via König's
Infinity Lemma on finitely branching trees of finite game approximations
(`existsWinsRepGame_forall_nat_imp_isSubdirectWeakeningRep_countable`,
`existsWinsRepGame_omega_imp_isSubdirectWeakeningRep_countable`). The ultraproduct lift to
arbitrary cardinalities and relativized weakening representations are formalized in
`GameUltraproduct.lean`. All proofs use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsSubdirectWeakeningRep`: membership in $\mathsf{RwkRA} = \mathbb{SP}\{\mathbf{wk}(X, \le)\}$
  (`main.tex:80-82`), via a separating family of homomorphisms into weakening relation algebras.
- `IsRepresentable.toSubdirectWeakeningRep`: embedding of single-poset representations into
  `IsSubdirectWeakeningRep`.
- `isSubdirectWeakeningRep_imp_existsWinsRepGame_omega`: forward direction of Proposition 1
  (`prop:repgame`, `main.tex:163-169`).
- `existsWinsRepGame_forall_nat_imp_isSubdirectWeakeningRep_countable`: finite-horizon completeness
  for countable algebras (`main.tex:170-185`).
- `existsWinsRepGame_omega_imp_isSubdirectWeakeningRep_countable`: backward direction of
  Proposition 1 for countable algebras (`main.tex:170-185`).

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`, Sections 1 and 2):
- `main.tex:80-82`: `IsSubdirectWeakeningRep`, `IsRepresentable.toSubdirectWeakeningRep`.
- `main.tex:163-185`: `isSubdirectWeakeningRep_imp_existsWinsRepGame_omega`,
  `existsWinsRepGame_forall_nat_imp_isSubdirectWeakeningRep_countable`,
  `existsWinsRepGame_omega_imp_isSubdirectWeakeningRep_countable`.

## Formalization notes

None.
-/

public section

universe u

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma FirstOrder FirstOrder.Language

section GameCompleteness

private def treeProj {Node : ℕ → Type*} (parent : ∀ {n}, Node (n + 1) → Node n) :
    ∀ {m n : ℕ}, m ≤ n → Node n → Node m
  | _, 0, h, v => (Nat.eq_zero_of_le_zero h) ▸ v
  | m, n + 1, h, v =>
    if hm : m = n + 1 then hm ▸ v
    else treeProj parent (Nat.le_of_lt_succ (lt_of_le_of_ne h hm)) (parent v)

private theorem treeProj_refl {Node : ℕ → Type*} (parent : ∀ {n}, Node (n + 1) → Node n) :
    ∀ {n : ℕ} (h : n ≤ n) (v : Node n), treeProj parent h v = v
  | 0, _, _ => rfl
  | _ + 1, _, v => by simp [treeProj]

private theorem treeProj_step {Node : ℕ → Type*} (parent : ∀ {n}, Node (n + 1) → Node n)
    {m n : ℕ} (h : m ≤ n + 1) (h' : m ≤ n) (v : Node (n + 1)) :
    treeProj parent h v = treeProj parent h' (parent v) := by
  have hne : m ≠ n + 1 := by omega
  simp [treeProj, hne]

private theorem treeProj_trans {Node : ℕ → Type*} (parent : ∀ {n}, Node (n + 1) → Node n) :
    ∀ {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (v : Node k),
      treeProj parent hij (treeProj parent hjk v) = treeProj parent (hij.trans hjk) v
  | _, _, 0, hij, hjk, _ => by
    obtain rfl := Nat.eq_zero_of_le_zero hjk
    obtain rfl := Nat.eq_zero_of_le_zero hij
    rfl
  | i, j, k + 1, hij, hjk, v => by
    by_cases hjk' : j = k + 1
    · subst hjk'; rw [treeProj_refl]
    · have hjk'' : j ≤ k := by omega
      rw [treeProj_step parent hjk hjk'' v,
        treeProj_step parent (hij.trans hjk) (hij.trans hjk'') v,
        treeProj_trans parent hij hjk'' (parent v)]

/-- König's Infinity Lemma on graded trees with finite levels, proved via Mathlib's
`exists_seq_forall_proj_of_forall_finite`. -/
private theorem konig_branch {Node : ℕ → Type*} (parent : ∀ {n}, Node (n + 1) → Node n)
    (hNonempty : ∀ n, Nonempty (Node n)) (hFin : ∀ n, Finite (Node n)) :
    ∃ f : ∀ n, Node n, ∀ n, parent (f (n + 1)) = f n := by
  have _ : Finite (Node 0) := hFin 0
  have _ : ∀ n, Nonempty (Node n) := hNonempty
  have hfib : ∀ i (u : Node i),
      {v : Node (i + 1) | treeProj parent (Nat.le_add_right i 1) v = u}.Finite :=
    fun i _ ↦ Set.toFinite _
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (treeProj parent)
    (fun {i} v ↦ treeProj_refl parent le_rfl v)
    (fun {i j k} hij hjk v ↦ treeProj_trans parent hij hjk v) hfib
  refine ⟨f, fun n ↦ ?_⟩
  have h := hf (Nat.le_add_right n 1)
  rwa [treeProj_step parent (Nat.le_add_right n 1) le_rfl (f (n + 1)),
    treeProj_refl parent le_rfl] at h

private inductive ChallengeSpec (A : Type u) : Type u
  | inv (i j : ℕ) (a : A) | join (i j : ℕ) (a b c : A)
  | comp (i j k : ℕ) (a b : A) | wit (i j : ℕ) (a b c : A)

private instance {A : Type u} [One A] : Nonempty (ChallengeSpec A) := ⟨.inv 0 0 1⟩

private instance {A : Type u} [Countable A] : Countable (ChallengeSpec A) := by
  let enc : ChallengeSpec A → (Fin 4 × ℕ × ℕ × ℕ) × (A × A × A)
    | .inv i j a => ((0, i, j, 0), (a, a, a)) | .join i j a b c => ((1, i, j, 0), (a, b, c))
    | .comp i j k a b => ((2, i, j, k), (a, b, a)) | .wit i j a b c => ((3, i, j, 0), (a, b, c))
  refine Function.Injective.countable (f := enc) fun x y h ↦ ?_
  cases x <;> cases y <;> simp only [enc, Prod.mk.injEq, Fin.reduceEq, false_and] at h <;>
    simp_all

private structure PairRepData (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A]
    (a b : A) : Type (u + 1) where
  carrier : Type
  instPO : PartialOrder carrier
  hom : Hom A (WeakeningRel carrier)
  disc : ∃ x y : carrier, (x, y) ∈ hom a ∧ (x, y) ∉ hom b

section MainCompleteness

variable {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]

private structure FairPlayWitness (a b : A) : Type (u + 1) where
  net : ℕ → Network A
  pt : ∀ step : ℕ, ℕ → (net step).nodes
  cons : ∀ step : ℕ, (net step).IsConsistent
  mono : ∀ step {m k : ℕ}, m < step + 2 → k < step + 2 → ∀ {c : A},
    c ∈ (net step).label (pt step m) (pt step k) →
    c ∈ (net (step + 1)).label (pt (step + 1) m) (pt (step + 1) k)
  init_a : a ∈ (net 0).label (pt 0 0) (pt 0 1)
  init_b : ~b ∈ (net 0).label (pt 0 1) (pt 0 0)
  fair_join : ∀ (m k : ℕ) (c d e : A),
    (∃ step₀, m < step₀ + 2 ∧ k < step₀ + 2 ∧
      c ∈ (net step₀).label (pt step₀ m) (pt step₀ k)) → c ≤ d ⊔ e →
    ∃ step, m < step + 2 ∧ k < step + 2 ∧
      (d ∈ (net step).label (pt step m) (pt step k) ∨
       e ∈ (net step).label (pt step m) (pt step k))
  fair_inv : ∀ (m k : ℕ) (c : A),
    ∃ step, m < step + 2 ∧ k < step + 2 ∧
      (c ∈ (net step).label (pt step m) (pt step k) ∨
       ~c ∈ (net step).label (pt step k) (pt step m))
  fair_comp : ∀ (m k r : ℕ) (c d : A),
    (∃ step₁, m < step₁ + 2 ∧ k < step₁ + 2 ∧
      c ∈ (net step₁).label (pt step₁ m) (pt step₁ k)) →
    (∃ step₂, k < step₂ + 2 ∧ r < step₂ + 2 ∧
      d ∈ (net step₂).label (pt step₂ k) (pt step₂ r)) →
    ∃ step, m < step + 2 ∧ r < step + 2 ∧ c * d ∈ (net step).label (pt step m) (pt step r)
  fair_wit : ∀ (m k : ℕ) (c d e : A),
    (∃ step₀, m < step₀ + 2 ∧ k < step₀ + 2 ∧
      c ∈ (net step₀).label (pt step₀ m) (pt step₀ k)) → c = d * e →
    ∃ (w step : ℕ), m < step + 2 ∧ w < step + 2 ∧ k < step + 2 ∧
      d ∈ (net step).label (pt step m) (pt step w) ∧
      e ∈ (net step).label (pt step w) (pt step k)

private theorem FairPlayWitness.mono_le {a b : A} (W : FairPlayWitness (A := A) a b)
    {s₁ s₂ m k : ℕ} (hs : s₁ ≤ s₂) (hm : m < s₁ + 2) (hk : k < s₁ + 2) {c : A}
    (hc : c ∈ (W.net s₁).label (W.pt s₁ m) (W.pt s₁ k)) :
    c ∈ (W.net s₂).label (W.pt s₂ m) (W.pt s₂ k) := by
  induction hs with
  | refl => exact hc
  | @step s hs ih =>
    exact W.mono s (hm.trans_le (Nat.add_le_add_right hs 2))
      (hk.trans_le (Nat.add_le_add_right hs 2)) ih

private structure FinNet (B : Type u) [One B] [Top B] : Type u where
  nodes : Finset ℕ
  label : ℕ → ℕ → Finset B
  one_mem : ∀ x ∈ nodes, (1 : B) ∈ label x x
  top_mem : ∀ x ∈ nodes, ∀ y ∈ nodes, (⊤ : B) ∈ label x y

private def FinNet.extend {B : Type u} [DecidableEq B] [One B] [Top B]
    (N : FinNet B) (x y : ℕ) (c : B) : FinNet B where
  nodes := insert y N.nodes
  label z w :=
    if y ∈ N.nodes then if z = x ∧ w = y then insert c (N.label z w) else N.label z w
    else if z = y ∧ w = y then {1, ⊤} else if z = x ∧ w = y then {c, ⊤}
      else if z = y ∨ w = y then {⊤} else N.label z w
  one_mem z hz := by
    by_cases hy : y ∈ N.nodes
    · rw [ite_eq_left hy]
      have hz' : z ∈ N.nodes := (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hy) id
      split_ifs <;> simp [N.one_mem z hz']
    · simp only [hy, ↓reduceIte]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · simp
      · have hne : z ≠ y := fun h ↦ hy (h ▸ hz')
        simp [hne, N.one_mem z hz']
  top_mem z hz w hw := by
    by_cases hy : y ∈ N.nodes
    · have hz' : z ∈ N.nodes := (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hy) id
      have hw' : w ∈ N.nodes := (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hy) id
      rw [ite_eq_left hy]; split_ifs <;> simp [N.top_mem z hz' w hw']
    · simp only [hy, ↓reduceIte]
      have hsub := And.intro (Finset.mem_insert.mp hz) (Finset.mem_insert.mp hw)
      split_ifs with h1 h2 h3 <;> try simp
      push Not at h3
      exact N.top_mem z (hsub.1.resolve_left h3.1) w (hsub.2.resolve_left h3.2)

private theorem FinNet.mem_extend_left {B : Type u} [DecidableEq B] [One B] [Top B]
    (N : FinNet B) {x y : ℕ} (hx : x ∈ N.nodes) (c : B) : c ∈ (N.extend x y c).label x y := by
  dsimp [FinNet.extend]
  by_cases hy : y ∈ N.nodes
  · rw [ite_eq_left hy, ite_eq_left ⟨rfl, rfl⟩]; exact Finset.mem_insert_self c _
  · have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
    rw [ite_eq_right hy, ite_eq_right fun h ↦ hxy h.1, ite_eq_left ⟨rfl, rfl⟩]
    exact Finset.mem_insert_self c _

private theorem FinNet.mem_extend_of_mem {B : Type u} [DecidableEq B] [One B] [Top B]
    (N : FinNet B) {x y u w : ℕ} (d c : B) (hu : u ∈ N.nodes) (hw : w ∈ N.nodes)
    (hc : c ∈ N.label u w) : c ∈ (N.extend x y d).label u w := by
  dsimp [FinNet.extend]
  by_cases hy : y ∈ N.nodes
  · rw [ite_eq_left hy]; split_ifs; exacts [Finset.mem_insert_of_mem hc, hc]
  · rw [ite_eq_right hy]
    have huy : u ≠ y := fun h ↦ hy (h ▸ hu)
    have hwy : w ≠ y := fun h ↦ hy (h ▸ hw)
    simp [huy, hwy, hc]

private theorem FinNet.mem_extend_mem {B : Type u} [DecidableEq B] [One B] [Top B]
    {N : FinNet B} {x y z w : ℕ} {c d : B} (hy : y ∈ N.nodes)
    (hd : d ∈ (N.extend x y c).label z w) : (z = x ∧ w = y ∧ d = c) ∨ d ∈ N.label z w := by
  dsimp [FinNet.extend] at hd; rw [ite_eq_left hy] at hd
  split_ifs at hd with h1
  · rcases Finset.mem_insert.mp hd with rfl | hd'
    exacts [Or.inl ⟨h1.1, h1.2, rfl⟩, Or.inr hd']
  · exact Or.inr hd

private theorem FinNet.mem_extend_fresh {B : Type u} [DecidableEq B] [One B] [Top B]
    {N : FinNet B} {x y z w : ℕ} {c d : B} (hy : y ∉ N.nodes)
    (hd : d ∈ (N.extend x y c).label z w) :
    (z = y ∧ w = y ∧ (d = 1 ∨ d = ⊤)) ∨ (z = x ∧ w = y ∧ (d = c ∨ d = ⊤)) ∨
    ((z = y ∨ w = y) ∧ d = ⊤) ∨ (z ≠ y ∧ w ≠ y ∧ d ∈ N.label z w) := by
  dsimp [FinNet.extend] at hd; rw [ite_eq_right hy] at hd
  split_ifs at hd with h1 h2 h3
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hd; exact Or.inl ⟨h1.1, h1.2, hd⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    exact Or.inr (Or.inl ⟨h2.1, h2.2, hd⟩)
  · rw [Finset.mem_singleton] at hd; exact Or.inr (Or.inr (Or.inl ⟨h3, hd⟩))
  · push Not at h3; exact Or.inr (Or.inr (Or.inr ⟨h3.1, h3.2, hd⟩))

private def FinNet.toNetwork (N : FinNet A) : Network A where
  nodes := ULift.{u} {x : ℕ // x ∈ N.nodes}
  label x y := (N.label x.down.1 y.down.1 : Set A)
  one_mem x := Finset.mem_coe.mpr (N.one_mem x.down.1 x.down.2)
  top_mem x y := Finset.mem_coe.mpr (N.top_mem x.down.1 x.down.2 y.down.1 y.down.2)

private def finNet_extend_hom_in [DecidableEq A] (N : FinNet A)
    {x y : ℕ} (hx : x ∈ N.nodes) (hy : y ∈ N.nodes) (c : A)
    (M : Network A) (f : Network.PrenetworkHom N.toNetwork M)
    (hc : c ∈ M.label (f ⟨⟨x, hx⟩⟩) (f ⟨⟨y, hy⟩⟩)) :
    Network.PrenetworkHom (N.extend x y c).toNetwork M where
  toFun u :=
    f ⟨⟨u.down.1, (Finset.mem_insert.mp u.down.2).elim (fun h ↦ by rw [h]; exact hy) id⟩⟩
  injective _ _ h :=
    congrArg ULift.up (Subtype.ext (congrArg (fun z ↦ z.down.1) (f.injective h)))
  map_label u₁ u₂ d hd := by
    rcases u₁ with ⟨⟨k₁, _⟩⟩; rcases u₂ with ⟨⟨k₂, _⟩⟩
    dsimp [FinNet.toNetwork, FinNet.extend] at hd
    rw [Finset.mem_coe, ite_eq_left hy] at hd
    split_ifs at hd with hxy
    · rcases Finset.mem_insert.mp hd with rfl | hd'
      · rcases hxy with ⟨rfl, rfl⟩; exact hc
      · exact f.map_label _ _ (Finset.mem_coe.mpr hd')
    · exact f.map_label _ _ (Finset.mem_coe.mpr hd)

private def finNet_extend_hom_fresh [DecidableEq A] (N : FinNet A)
    {x y : ℕ} (hx : x ∈ N.nodes) (hy : y ∈ N.nodes) (d e : A)
    (z : ℕ) (hzNot : z ∉ N.nodes) (M : Network A) (f : Network.PrenetworkHom N.toNetwork M)
    (w : M.nodes) (hwNot : ∀ u : ℕ, ∀ hu : u ∈ N.nodes, f ⟨⟨u, hu⟩⟩ ≠ w)
    (hd : d ∈ M.label (f ⟨⟨x, hx⟩⟩) w) (he : e ∈ M.label w (f ⟨⟨y, hy⟩⟩)) :
    Network.PrenetworkHom ((N.extend x z d).extend z y e).toNetwork M := by
  have hyIn : y ∈ (N.extend x z d).nodes := Finset.mem_insert_of_mem hy
  have memN : ∀ {k : ℕ}, k ∈ ((N.extend x z d).extend z y e).nodes → k ≠ z → k ∈ N.nodes :=
    fun {k} hk hkz ↦ (Finset.mem_insert.mp hk).elim (fun h ↦ h ▸ hy) fun h ↦
      (Finset.mem_insert.mp h).elim (fun h' ↦ absurd h' hkz) id
  refine
    { toFun := fun u ↦ if hu : u.down.1 ∈ N.nodes then f ⟨⟨u.down.1, hu⟩⟩ else w
      injective := fun u₁ u₂ h ↦ ?_
      map_label := fun u₁ u₂ c hc ↦ ?_ }
  · obtain ⟨⟨k₁, hk1⟩⟩ := u₁
    obtain ⟨⟨k₂, hk2⟩⟩ := u₂
    dsimp only at h
    by_cases h1 : k₁ ∈ N.nodes <;> by_cases h2 : k₂ ∈ N.nodes
    · simp only [dite_eq_left h1, dite_eq_left h2] at h
      exact congrArg ULift.up (Subtype.ext (congrArg (fun q ↦ q.down.1) (f.injective h)))
    · simp only [dite_eq_left h1, dite_eq_right h2] at h; exact absurd h (hwNot _ h1)
    · simp only [dite_eq_right h1, dite_eq_left h2] at h; exact absurd h.symm (hwNot _ h2)
    · have hu1 : k₁ = z := by_contra fun hne ↦ h1 (memN hk1 hne)
      have hu2 : k₂ = z := by_contra fun hne ↦ h2 (memN hk2 hne)
      exact congrArg ULift.up (Subtype.ext (hu1.trans hu2.symm))
  · obtain ⟨⟨k₁, hk1⟩⟩ := u₁
    obtain ⟨⟨k₂, hk2⟩⟩ := u₂
    dsimp only
    change c ∈ ((N.extend x z d).extend z y e).label k₁ k₂ at hc
    rcases FinNet.mem_extend_mem hyIn hc with ⟨rfl, rfl, rfl⟩ | hc'
    · simp only [dite_eq_right hzNot, dite_eq_left hy]; exact he
    · rcases FinNet.mem_extend_fresh hzNot hc' with
        ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨hk1z, hk2z, hcN⟩
      · simp only [dite_eq_right hzNot]; exact M.one_mem _
      · exact M.top_mem _ _
      · simp only [dite_eq_left hx, dite_eq_right hzNot]; exact hd
      · exact M.top_mem _ _
      · exact M.top_mem _ _
      · simp only [dite_eq_left (memN hk1 hk1z), dite_eq_left (memN hk2 hk2z)]
        exact f.map_label _ _ (Finset.mem_coe.mpr hcN)

private def finCons (N : FinNet A) : Prop :=
  ∀ x ∈ N.nodes, ∀ y ∈ N.nodes, ∀ c ∈ N.label x y, ~c ∉ N.label y x

private def finInitChoice {B : Type u} [One B] [Top B] [HasTilde B] [DecidableEq B]
    (a b : B) (choice : Bool) : FinNet B × (ℕ → ℕ) :=
  if choice then
    (⟨{0}, fun _ _ ↦ {⊤, 1, a, ~b}, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩, fun _ ↦ 0)
  else
    (⟨{0, 1}, fun z w ↦
      if z = 0 ∧ w = 1 then {⊤, a} else if z = 1 ∧ w = 0 then {⊤, ~b} else {⊤, 1},
      fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp,
      fun _ _ _ _ ↦ by split_ifs <;> simp⟩,
     fun m ↦ if m = 0 then 0 else 1)

private noncomputable def finValidChoice [DecidableEq A] (sched : ℕ → ChallengeSpec A) (step : ℕ)
    (N : FinNet A) (p : ℕ → ℕ) (choice : Fin (step + 3)) : Option (FinNet A × (ℕ → ℕ)) := by
  classical
  exact match sched step with
  | .join i j c d e =>
    if i < step + 2 ∧ j < step + 2 ∧ c ∈ N.label (p i) (p j) ∧ c ≤ d ⊔ e then
      if choice.1 = 0 then some (N.extend (p i) (p j) d, p)
      else if choice.1 = 1 then some (N.extend (p i) (p j) e, p) else none
    else if choice.1 = 0 then some (N, p) else none
  | .inv i j c =>
    if i < step + 2 ∧ j < step + 2 then
      if choice.1 = 0 then some (N.extend (p i) (p j) c, p)
      else if choice.1 = 1 then some (N.extend (p j) (p i) (~c), p) else none
    else if choice.1 = 0 then some (N, p) else none
  | .comp i j k c d =>
    if i < step + 2 ∧ j < step + 2 ∧ k < step + 2 ∧
        c ∈ N.label (p i) (p j) ∧ d ∈ N.label (p j) (p k) then
      if choice.1 = 0 then some (N.extend (p i) (p k) (c * d), p) else none
    else if choice.1 = 0 then some (N, p) else none
  | .wit i j c d e =>
    if i < step + 2 ∧ j < step + 2 ∧ c ∈ N.label (p i) (p j) ∧ c = d * e then
      let fresh := N.nodes.sup id + 1
      let opts := (insert fresh N.nodes).toList
      if hIdx : choice.1 < opts.length then
        let z := opts[choice.1]
        some ((N.extend (p i) z d).extend z (p j) e, fun m ↦ if m = step + 2 then z else p m)
      else none
    else if choice.1 = 0 then some (N, p) else none

private def FinGameValid [DecidableEq A] (sched : ℕ → ChallengeSpec A) (a b : A) :
    ℕ → FinNet A × (ℕ → ℕ) → Type u
  | 0, st => ULift.{u} (PLift ((∃ c : Bool, finInitChoice a b c = st) ∧ finCons st.1))
  | n + 1, st =>
    Σ prev : Σ st₀, FinGameValid sched a b n st₀,
      ULift.{u} (PLift
        ((∃ ch : Fin (n + 3), finValidChoice sched n prev.1.1 prev.1.2 ch = some st) ∧
          finCons st.1))

private noncomputable def buildFairPlayFromFinite [Countable A]
    (hFin : ∀ n : ℕ, ExistsWinsRepGame A n) {a b : A} (hab : ¬(a ≤ b)) :
    FairPlayWitness (A := A) a b := by
  classical
  have hEnum := exists_surjective_nat (ChallengeSpec A)
  let enum := Classical.choose hEnum
  have enum_surj : Function.Surjective enum := Classical.choose_spec hEnum
  let sched : ℕ → ChallengeSpec A := fun step ↦ enum (Nat.unpair step).1
  let StepState := fun n ↦ Σ st, FinGameValid sched a b n st
  have hNodeFin : ∀ n, Finite (StepState n) := by
    intro n; induction n with
    | zero =>
      refine Finite.of_injective (f := fun s : StepState 0 ↦ Classical.choose s.2.down.down.1)
        fun s₁ s₂ h ↦ ?_
      dsimp only at h
      have hSt : s₁.1 = s₂.1 := (Classical.choose_spec s₁.2.down.down.1).symm.trans
        ((congrArg (finInitChoice a b) h).trans (Classical.choose_spec s₂.2.down.down.1))
      rcases s₁ with ⟨st₁, ⟨⟨p₁⟩⟩⟩; rcases s₂ with ⟨st₂, ⟨⟨p₂⟩⟩⟩
      dsimp only at hSt; subst hSt; rfl
    | succ n ih =>
      have := ih
      let Sub := fun prev : StepState n ↦ {st : FinNet A × (ℕ → ℕ) //
        (∃ ch : Fin (n + 3), finValidChoice sched n prev.1.1 prev.1.2 ch = some st) ∧ finCons st.1}
      let e : StepState (n + 1) ≃ Σ prev : StepState n, Sub prev :=
        { toFun := fun s ↦ ⟨s.2.1, ⟨s.1, s.2.2.down.down⟩⟩
          invFun := fun p ↦ ⟨p.2.1, ⟨p.1, ⟨⟨p.2.2⟩⟩⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have : ∀ prev : StepState n, Finite (Sub prev) := fun prev ↦
        Finite.of_injective (f := fun s : Sub prev ↦ Classical.choose s.2.1) fun s₁ s₂ h ↦ by
          apply Subtype.ext
          dsimp only at h
          have h1 := Classical.choose_spec s₁.2.1
          rw [h] at h1
          exact Option.some.inj (h1.symm.trans (Classical.choose_spec s₂.2.1))
      exact Finite.of_equiv _ e.symm
  have hConsOfHom : ∀ {N : FinNet A} {M : Network A},
      M.IsConsistent → Network.PrenetworkHom N.toNetwork M → finCons N :=
    fun {N M} hM f u hu v hv c hc hnc ↦ (Network.isConsistent_iff M).mp hM
      (f ⟨⟨u, hu⟩⟩) (f ⟨⟨v, hv⟩⟩) c
      (f.map_label ⟨⟨u, hu⟩⟩ ⟨⟨v, hv⟩⟩ (Finset.mem_coe.mpr hc))
      (f.map_label ⟨⟨v, hv⟩⟩ ⟨⟨u, hu⟩⟩ (Finset.mem_coe.mpr hnc))
  let GoodAt (n k : ℕ) : Prop :=
    ∃ (sk : StepState k) (Mk : Network A) (fk : Network.PrenetworkHom sk.1.1.toNetwork Mk),
      (∀ m : ℕ, sk.1.2 m ∈ sk.1.1.nodes) ∧ sk.1.1.nodes.card ≤ k + 2 ∧
      ExistsWinsFromNat A (n - k) Mk
  have hNodeNonempty : ∀ n, Nonempty (StepState n) := by
    intro n
    obtain ⟨N₀, x, y, ha, hnb, hW₀⟩ := (existsWinsRepGame_iff (A := A) n).mp (hFin n) a b hab
    rw [existsWinsFrom_nat] at hW₀
    have hBase : GoodAt n 0 := by
      by_cases hxy : x = y
      · subst hxy
        let f₀ : Network.PrenetworkHom (finInitChoice a b true).1.toNetwork N₀ :=
          { toFun := fun _ ↦ x
            injective := fun u₁ u₂ _ ↦ by
              have hu1 := u₁.down.2
              have hu2 := u₂.down.2
              simp only [finInitChoice, ↓reduceIte, Finset.mem_singleton] at hu1 hu2
              exact ULift.ext (Subtype.ext (hu1.trans hu2.symm))
            map_label := fun _ _ _ hc ↦ by
              simp only [FinNet.toNetwork, finInitChoice, ↓reduceIte, Finset.coe_insert,
                Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
              rcases hc with rfl | rfl | rfl | rfl
              exacts [N₀.top_mem x x, N₀.one_mem x, ha, hnb] }
        exact ⟨⟨finInitChoice a b true, ⟨⟨⟨true, rfl⟩, hConsOfHom hW₀.isConsistent f₀⟩⟩⟩, N₀, f₀,
          fun _ ↦ by simp [finInitChoice], by simp [finInitChoice], by simpa using hW₀⟩
      · let f₀ : Network.PrenetworkHom (finInitChoice a b false).1.toNetwork N₀ :=
          { toFun := fun u ↦ if u.down.1 = 0 then x else y
            injective := fun u₁ u₂ hEq ↦ by
              have hu1 := u₁.down.2
              have hu2 := u₂.down.2
              simp only [finInitChoice, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
                Finset.mem_singleton] at hu1 hu2
              rcases hu1 with h1' | h1' <;> rcases hu2 with h2' | h2'
              · exact ULift.ext (Subtype.ext (h1'.trans h2'.symm))
              · simp [h1', h2', hxy] at hEq
              · simp [h1', h2', Ne.symm hxy] at hEq
              · exact ULift.ext (Subtype.ext (h1'.trans h2'.symm))
            map_label := fun u₁ u₂ _ hc ↦ by
              have hu1 := u₁.down.2
              have hu2 := u₂.down.2
              simp only [finInitChoice, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
                Finset.mem_singleton] at hu1 hu2
              rcases hu1 with h1' | h1' <;> rcases hu2 with h2' | h2' <;>
                (simp only [FinNet.toNetwork, finInitChoice, Bool.false_eq_true, ↓reduceIte,
                  Finset.mem_coe] at hc
                 rw [h1', h2'] at hc ⊢)
              · rw [ite_eq_right (by decide : ¬(0 = 0 ∧ 0 = 1)),
                  ite_eq_right (by decide : ¬(0 = 1 ∧ 0 = 0)),
                  Finset.mem_insert, Finset.mem_singleton] at hc
                rw [ite_eq_left (by decide : 0 = 0)]
                rcases hc with rfl | rfl <;> first | exact N₀.top_mem x x | exact N₀.one_mem x
              · rw [ite_eq_left (by decide : 0 = 0 ∧ 1 = 1),
                  Finset.mem_insert, Finset.mem_singleton] at hc
                rw [ite_eq_left (by decide : 0 = 0), ite_eq_right (by decide : ¬(1 = 0))]
                rcases hc with rfl | rfl <;> first | exact N₀.top_mem x y | exact ha
              · rw [ite_eq_right (by decide : ¬(1 = 0 ∧ 0 = 1)),
                  ite_eq_left (by decide : 1 = 1 ∧ 0 = 0),
                  Finset.mem_insert, Finset.mem_singleton] at hc
                rw [ite_eq_right (by decide : ¬(1 = 0)), ite_eq_left (by decide : 0 = 0)]
                rcases hc with rfl | rfl <;> first | exact N₀.top_mem y x | exact hnb
              · rw [ite_eq_right (by decide : ¬(1 = 0 ∧ 1 = 1)),
                  ite_eq_right (by decide : ¬(1 = 1 ∧ 1 = 0)),
                  Finset.mem_insert, Finset.mem_singleton] at hc
                rw [ite_eq_right (by decide : ¬(1 = 0))]
                rcases hc with rfl | rfl <;> first | exact N₀.top_mem y y | exact N₀.one_mem y }
        exact ⟨⟨finInitChoice a b false, ⟨⟨⟨false, rfl⟩, hConsOfHom hW₀.isConsistent f₀⟩⟩⟩, N₀,
          f₀, fun _ ↦ by
            dsimp [finInitChoice]
            split_ifs <;> simp,
          by simp [finInitChoice], by simpa using hW₀⟩
    have hChain : ∀ (k : ℕ), k ≤ n → GoodAt n k := by
      intro k; induction k with
      | zero => intro _; exact hBase
      | succ k ih =>
        intro hk
        obtain ⟨⟨⟨N, p⟩, hsk⟩, Mk, fk, hptk, hCardk, hWk⟩ := ih (Nat.le_of_succ_le hk)
        dsimp only at fk hptk hCardk
        rw [show n - k = (n - (k + 1)) + 1 by omega, existsWinsFromNat_succ, repGameStep_iff]
          at hWk
        have hConsSk : finCons N := by
          cases k with
          | zero => exact hsk.down.down.2
          | succ _ => exact hsk.2.down.down.2
        have hTriv :
            finValidChoice sched k N p ⟨0, by omega⟩ = some (N, p) → GoodAt n (k + 1) := by
          intro hInact
          obtain ⟨Mk1, g, _, hWk1⟩ := hWk.2.1 (fk ⟨⟨p 0, hptk 0⟩⟩)
            (fk ⟨⟨p 0, hptk 0⟩⟩) 1 1 1 (Mk.one_mem _) le_sup_left
          exact ⟨⟨(N, p), ⟨⟨(N, p), hsk⟩, ⟨⟨⟨⟨0, by omega⟩, hInact⟩, hConsSk⟩⟩⟩⟩,
            Mk1, g.comp fk, hptk, by dsimp only; omega, hWk1⟩
        have hExtStep : ∀ {u v : ℕ} (hu : u ∈ N.nodes) (hv : v ∈ N.nodes) (c : A)
            (ch : Fin (k + 3)), finValidChoice sched k N p ch = some (N.extend u v c, p) →
            ∀ {Mk1 : Network A} (g : Network.PrenetworkHom Mk Mk1),
            c ∈ Mk1.label (g (fk ⟨⟨u, hu⟩⟩)) (g (fk ⟨⟨v, hv⟩⟩)) →
            ExistsWinsFromNat A (n - (k + 1)) Mk1 → GoodAt n (k + 1) := by
          intro u v hu hv c ch hCh Mk1 g hc hWk1
          let fk1 := finNet_extend_hom_in N hu hv c Mk1 (g.comp fk) hc
          refine ⟨⟨(N.extend u v c, p),
              ⟨⟨(N, p), hsk⟩, ⟨⟨⟨ch, hCh⟩, hConsOfHom hWk1.isConsistent fk1⟩⟩⟩⟩,
            Mk1, fk1, fun m ↦ Finset.mem_insert_of_mem (hptk m), ?_, hWk1⟩
          dsimp only [FinNet.extend]; rw [Finset.insert_eq_of_mem hv]; omega
        cases hSch : sched k with
        | join i j c d e =>
          by_cases hAct : i < k + 2 ∧ j < k + 2 ∧ c ∈ N.label (p i) (p j) ∧ c ≤ d ⊔ e
          · obtain ⟨Mk1, g, hd | he, hWk1⟩ := hWk.2.1
              (fk ⟨⟨p i, hptk i⟩⟩) (fk ⟨⟨p j, hptk j⟩⟩) c d e
              (fk.map_label ⟨⟨p i, hptk i⟩⟩ ⟨⟨p j, hptk j⟩⟩ (Finset.mem_coe.mpr hAct.2.2.1))
              hAct.2.2.2
            · exact hExtStep (hptk i) (hptk j) d ⟨0, by omega⟩
                (by simp [finValidChoice, hSch, hAct]) g hd hWk1
            · exact hExtStep (hptk i) (hptk j) e ⟨1, by omega⟩
                (by simp [finValidChoice, hSch, hAct]) g he hWk1
          · exact hTriv (by simp [finValidChoice, hSch, hAct])
        | inv i j c =>
          by_cases hAct : i < k + 2 ∧ j < k + 2
          · obtain ⟨Mk1, g, hc | hnc, hWk1⟩ := hWk.2.2.1
              (fk ⟨⟨p i, hptk i⟩⟩) (fk ⟨⟨p j, hptk j⟩⟩) c (~c) rfl
            · exact hExtStep (hptk i) (hptk j) c ⟨0, by omega⟩
                (by simp [finValidChoice, hSch, hAct]) g hc hWk1
            · exact hExtStep (hptk j) (hptk i) (~c) ⟨1, by omega⟩
                (by simp [finValidChoice, hSch, hAct]) g hnc hWk1
          · exact hTriv (by simp [finValidChoice, hSch, hAct])
        | comp i j r c d =>
          by_cases hAct : i < k + 2 ∧ j < k + 2 ∧ r < k + 2 ∧
              c ∈ N.label (p i) (p j) ∧ d ∈ N.label (p j) (p r)
          · obtain ⟨Mk1, g, hmul, hWk1⟩ := hWk.2.2.2.1
              (fk ⟨⟨p i, hptk i⟩⟩) (fk ⟨⟨p j, hptk j⟩⟩) (fk ⟨⟨p r, hptk r⟩⟩) c d
              (fk.map_label ⟨⟨p i, hptk i⟩⟩ ⟨⟨p j, hptk j⟩⟩ (Finset.mem_coe.mpr hAct.2.2.2.1))
              (fk.map_label ⟨⟨p j, hptk j⟩⟩ ⟨⟨p r, hptk r⟩⟩ (Finset.mem_coe.mpr hAct.2.2.2.2))
            exact hExtStep (hptk i) (hptk r) (c * d) ⟨0, by omega⟩
              (by simp [finValidChoice, hSch, hAct]) g hmul hWk1
          · exact hTriv (by simp [finValidChoice, hSch, hAct])
        | wit i j c d e =>
          by_cases hAct : i < k + 2 ∧ j < k + 2 ∧ c ∈ N.label (p i) (p j) ∧ c = d * e
          · have hci := hptk i
            have hcj := hptk j
            obtain ⟨Mk1, g, w, hd, he, hWk1⟩ := hWk.2.2.2.2
              (fk ⟨⟨p i, hci⟩⟩) (fk ⟨⟨p j, hcj⟩⟩) c d e
              (fk.map_label ⟨⟨p i, hci⟩⟩ ⟨⟨p j, hcj⟩⟩ (Finset.mem_coe.mpr hAct.2.2.1))
              hAct.2.2.2
            let fresh := N.nodes.sup id + 1
            let opts := (insert fresh N.nodes).toList
            have hOptsLen : opts.length ≤ k + 3 := by
              dsimp only [opts]
              have := (Finset.length_toList (insert fresh N.nodes)).le.trans
                (Finset.card_insert_le _ _)
              omega
            have mkWitStep : ∀ (z : ℕ) (hzOpt : z ∈ insert fresh N.nodes)
                (fk1 : Network.PrenetworkHom
                  ((N.extend (p i) z d).extend z (p j) e).toNetwork Mk1),
                ((N.extend (p i) z d).extend z (p j) e).nodes.card ≤ k + 3 →
                GoodAt n (k + 1) := by
              intro z hzOpt fk1 hCard'
              let idx := opts.idxOf z
              have hIdx : idx < opts.length :=
                List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hzOpt)
              let p' : ℕ → ℕ := fun m ↦ if m = k + 2 then z else p m
              have hVal : finValidChoice sched k N p ⟨idx, hIdx.trans_le hOptsLen⟩ =
                  some ((N.extend (p i) z d).extend z (p j) e, p') := by
                have hcMem : d * e ∈ N.label (p i) (p j) := hAct.2.2.2 ▸ hAct.2.2.1
                dsimp only [finValidChoice]; rw [hSch]
                simp only [hAct.1, hAct.2.1, hcMem, hAct.2.2.2, and_self, ↓reduceIte]
                have hIdx' : idx < (insert fresh N.nodes).toList.length := hIdx
                rw [dite_eq_left hIdx']; simp [idx, List.getElem_idxOf hIdx', p', fresh, opts]
              exact ⟨⟨((N.extend (p i) z d).extend z (p j) e, p'),
                  ⟨⟨(N, p), hsk⟩, ⟨⟨⟨⟨idx, hIdx.trans_le hOptsLen⟩, hVal⟩,
                    hConsOfHom hWk1.isConsistent fk1⟩⟩⟩⟩,
                Mk1, fk1, fun m ↦ by
                  dsimp [p']; split_ifs
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self z N.nodes)
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hptk m)),
                hCard', hWk1⟩
            by_cases hwImg : ∃ u : ℕ, ∃ hu : u ∈ N.nodes, g (fk ⟨⟨u, hu⟩⟩) = w
            · obtain ⟨u, hu, rfl⟩ := hwImg
              refine mkWitStep u (Finset.mem_insert_of_mem hu)
                (finNet_extend_hom_in (N.extend (p i) u d) (Finset.mem_insert_of_mem hu)
                  (Finset.mem_insert_of_mem hcj) e Mk1
                  (finNet_extend_hom_in N hci hu d Mk1 (g.comp fk) hd) he) ?_
              dsimp [FinNet.extend]
              rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hcj),
                Finset.insert_eq_of_mem hu]
              omega
            · push Not at hwImg
              have hFreshNot : fresh ∉ N.nodes := fun hm ↦ by
                have hle := Finset.le_sup (f := id) hm
                dsimp [fresh] at hle
                omega
              refine mkWitStep fresh (Finset.mem_insert_self fresh N.nodes)
                (finNet_extend_hom_fresh N hci hcj d e fresh hFreshNot Mk1
                  (g.comp fk) w hwImg hd he) ?_
              dsimp [FinNet.extend]; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hcj)]
              exact (Finset.card_insert_le _ _).trans (by omega)
          · exact hTriv (by simp [finValidChoice, hSch, hAct])
    obtain ⟨sn, _, _, _, _, _⟩ := hChain n le_rfl
    exact ⟨sn⟩
  have hKonig := konig_branch (fun s ↦ s.2.1) hNodeNonempty hNodeFin
  let br := Classical.choose hKonig
  have hBr : ∀ n, (br (n + 1)).2.1 = br n := Classical.choose_spec hKonig
  have hPt : ∀ (step m : ℕ), (br step).1.2 m ∈ (br step).1.1.nodes := by
    intro step
    induction step with
    | zero =>
      intro m
      obtain ⟨b, hb⟩ := (br 0).2.down.down.1
      rw [← hb]
      cases b
      · dsimp [finInitChoice]
        split_ifs <;> simp
      · simp [finInitChoice]
    | succ step ih =>
      intro m
      obtain ⟨ch, hch⟩ := (br (step + 1)).2.2.down.down.1
      rw [hBr step] at hch
      dsimp only [finValidChoice] at hch
      cases hSch : sched step with
      | wit i j c d e =>
        rw [hSch] at hch
        dsimp only at hch
        split_ifs at hch
        · have hEq := Option.some.inj hch
          rw [← congrArg Prod.fst hEq, ← congrArg Prod.snd hEq]
          dsimp only
          split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih m))
        · have hEq := Option.some.inj hch
          rw [← congrArg Prod.fst hEq, ← congrArg Prod.snd hEq]
          exact ih m
      | join i j c d e | inv i j c | comp i j k c d =>
        rw [hSch] at hch
        dsimp only at hch
        split_ifs at hch <;>
          (have hEq := Option.some.inj hch
           rw [← congrArg Prod.fst hEq, ← congrArg Prod.snd hEq]
           first | exact Finset.mem_insert_of_mem (ih m) | exact ih m)
  let net : ℕ → Network A := fun s ↦ (br s).1.1.toNetwork
  let pt : ∀ s : ℕ, ℕ → (net s).nodes := fun s m ↦ ⟨⟨(br s).1.2 m, hPt s m⟩⟩
  have hMono : ∀ step {m k : ℕ}, m < step + 2 → k < step + 2 → ∀ {c : A},
      c ∈ (net step).label (pt step m) (pt step k) →
      c ∈ (net (step + 1)).label (pt (step + 1) m) (pt (step + 1) k) := by
    intro step m k hm hk c hc
    simp only [net, pt, FinNet.toNetwork, Finset.mem_coe] at hc ⊢
    obtain ⟨ch, hch⟩ := (br (step + 1)).2.2.down.down.1
    rw [hBr step] at hch
    dsimp only [finValidChoice] at hch
    cases hSch : sched step with
    | wit i j u v w =>
      rw [hSch] at hch
      dsimp only at hch
      split_ifs at hch
      · have hEq := Option.some.inj hch
        rw [← congrArg Prod.fst hEq, ← congrArg Prod.snd hEq]
        dsimp only
        rw [ite_eq_right (Nat.ne_of_lt hm), ite_eq_right (Nat.ne_of_lt hk)]
        exact FinNet.mem_extend_of_mem _ _ _
          (Finset.mem_insert_of_mem (hPt step m)) (Finset.mem_insert_of_mem (hPt step k))
          (FinNet.mem_extend_of_mem _ _ _ (hPt step m) (hPt step k) hc)
      · have hEq := Option.some.inj hch
        rw [← congrArg Prod.fst hEq, ← congrArg Prod.snd hEq]
        exact hc
    | join i j u v w | inv i j u | comp i j r u v =>
      rw [hSch] at hch
      dsimp only at hch
      split_ifs at hch <;>
        (have hEq := Option.some.inj hch
         rw [← congrArg Prod.fst hEq, ← congrArg Prod.snd hEq]
         first
           | exact FinNet.mem_extend_of_mem _ _ _ (hPt step m) (hPt step k) hc
           | exact hc)
  have hMonoLe : ∀ {s₁ s₂ m k : ℕ}, s₁ ≤ s₂ → m < s₁ + 2 → k < s₁ + 2 → ∀ {c : A},
      c ∈ (net s₁).label (pt s₁ m) (pt s₁ k) → c ∈ (net s₂).label (pt s₂ m) (pt s₂ k) := by
    intro s₁ s₂ m k hs hm hk c hc; induction hs with
    | refl => exact hc
    | @step s hs ih =>
      exact hMono s (hm.trans_le (Nat.add_le_add_right hs 2))
        (hk.trans_le (Nat.add_le_add_right hs 2)) ih
  have hMemBr : ∀ {s m k : ℕ} {c : A},
      c ∈ (net s).label (pt s m) (pt s k) →
      c ∈ (br s).1.1.label ((br s).1.2 m) ((br s).1.2 k) := fun hc ↦ hc
  have hInit : a ∈ (net 0).label (pt 0 0) (pt 0 1) ∧ ~b ∈ (net 0).label (pt 0 1) (pt 0 0) := by
    simp only [net, pt, FinNet.toNetwork, Finset.mem_coe]
    obtain ⟨b₀, hb₀⟩ := (br 0).2.down.down.1
    rw [← hb₀]
    cases b₀ <;> simp [finInitChoice]
  have hConsBr : ∀ s : ℕ, finCons (br s).1.1
    | 0 => (br 0).2.down.down.2
    | s + 1 => (br (s + 1)).2.2.down.down.2
  have hStepChoice : ∀ (cs : ChallengeSpec A) (bound : ℕ),
      ∃ (idx : ℕ) (ch : Fin (Nat.pair idx bound + 3)),
        let step := Nat.pair idx bound
        bound ≤ step ∧ sched step = cs ∧
        finValidChoice sched step (br step).1.1 (br step).1.2 ch = some (br (step + 1)).1 := by
    intro cs bound
    obtain ⟨idx, hidx⟩ := enum_surj cs
    let step := Nat.pair idx bound
    obtain ⟨ch, hch⟩ := (br (step + 1)).2.2.down.down.1
    rw [hBr step] at hch
    exact ⟨idx, ch, Nat.right_le_pair idx bound, by simp [sched, hidx], hch⟩
  refine ⟨net, pt, fun s ↦ (Network.isConsistent_iff (net s)).mpr fun x y c hc hnc ↦
      hConsBr s x.down.1 x.down.2 y.down.1 y.down.2 c hc hnc,
    hMono, hInit.1, hInit.2, ?_, ?_, ?_, ?_⟩
  · intro m k c d e ⟨step₀, hm₀, hk₀, hc₀⟩ hle
    obtain ⟨idx, ch, hbase, hsch, hch⟩ := hStepChoice (.join m k c d e) (max step₀ (max m k))
    let step := Nat.pair idx (max step₀ (max m k))
    have hm : m < step + 2 :=
      Nat.lt_of_le_of_lt (((le_max_left m k).trans (le_max_right _ _)).trans hbase) (by omega)
    have hk : k < step + 2 :=
      Nat.lt_of_le_of_lt (((le_max_right m k).trans (le_max_right _ _)).trans hbase) (by omega)
    have hc' := hMemBr (hMonoLe ((le_max_left _ _).trans hbase) hm₀ hk₀ hc₀)
    dsimp only [finValidChoice] at hch; rw [hsch] at hch; dsimp only at hch
    rw [ite_eq_left ⟨hm, hk, hc', hle⟩] at hch
    refine ⟨step + 1, by omega, by omega, ?_⟩
    simp only [net, pt, FinNet.toNetwork, Finset.mem_coe]
    split_ifs at hch <;>
      (have hEq := Option.some.inj hch
       rw [← congrArg Prod.fst hEq, ← congrArg Prod.snd hEq]
       first
         | exact Or.inl (FinNet.mem_extend_left _ (hPt step m) _)
         | exact Or.inr (FinNet.mem_extend_left _ (hPt step m) _))
  · intro m k c
    obtain ⟨idx, ch, hbase, hsch, hch⟩ := hStepChoice (.inv m k c) (max m k)
    let step := Nat.pair idx (max m k)
    have hm : m < step + 2 :=
      Nat.lt_of_le_of_lt ((le_max_left m k).trans hbase) (by omega)
    have hk : k < step + 2 :=
      Nat.lt_of_le_of_lt ((le_max_right m k).trans hbase) (by omega)
    dsimp only [finValidChoice] at hch; rw [hsch] at hch; dsimp only at hch
    rw [ite_eq_left ⟨hm, hk⟩] at hch
    refine ⟨step + 1, by omega, by omega, ?_⟩
    simp only [net, pt, FinNet.toNetwork, Finset.mem_coe]
    split_ifs at hch <;>
      (have hEq := Option.some.inj hch
       rw [← congrArg Prod.fst hEq, ← congrArg Prod.snd hEq]
       first
         | exact Or.inl (FinNet.mem_extend_left _ (hPt step m) _)
         | exact Or.inr (FinNet.mem_extend_left _ (hPt step k) _))
  · intro m k r c d ⟨step₁, hm₁, hk₁, hc₁⟩ ⟨step₂, hk₂, hr₂, hd₂⟩
    let base := max (max step₁ step₂) (max m (max k r))
    obtain ⟨idx, ch, hbase, hsch, hch⟩ := hStepChoice (.comp m k r c d) base
    let step := Nat.pair idx base
    have hm : m < step + 2 :=
      Nat.lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans hbase) (by omega)
    have hk : k < step + 2 := Nat.lt_of_le_of_lt
      (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hbase))
      (by omega)
    have hr : r < step + 2 := Nat.lt_of_le_of_lt
      (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hbase))
      (by omega)
    have hc' :=
      hMemBr (hMonoLe (((le_max_left _ _).trans (le_max_left _ _)).trans hbase) hm₁ hk₁ hc₁)
    have hd' := hMemBr
      (hMonoLe (((le_max_right _ _).trans (le_max_left _ _)).trans hbase) hk₂ hr₂ hd₂)
    dsimp only [finValidChoice] at hch; rw [hsch] at hch; dsimp only at hch
    rw [ite_eq_left ⟨hm, hk, hr, hc', hd'⟩] at hch
    refine ⟨step + 1, by omega, by omega, ?_⟩
    simp only [net, pt, FinNet.toNetwork, Finset.mem_coe]
    split_ifs at hch
    have hEq := Option.some.inj hch
    rw [← congrArg Prod.fst hEq, ← congrArg Prod.snd hEq]
    exact FinNet.mem_extend_left _ (hPt step m) _
  · intro m k c d e ⟨step₀, hm₀, hk₀, hc₀⟩ heq
    obtain ⟨idx, ch, hbase, hsch, hch⟩ := hStepChoice (.wit m k c d e) (max step₀ (max m k))
    let step := Nat.pair idx (max step₀ (max m k))
    have hm : m < step + 2 :=
      Nat.lt_of_le_of_lt (((le_max_left m k).trans (le_max_right _ _)).trans hbase) (by omega)
    have hk : k < step + 2 :=
      Nat.lt_of_le_of_lt (((le_max_right m k).trans (le_max_right _ _)).trans hbase) (by omega)
    have hc' := hMemBr (hMonoLe ((le_max_left _ _).trans hbase) hm₀ hk₀ hc₀)
    dsimp only [finValidChoice] at hch; rw [hsch] at hch; dsimp only at hch
    rw [ite_eq_left ⟨hm, hk, hc', heq⟩] at hch
    split_ifs at hch
    have hEq := Option.some.inj hch
    refine ⟨step + 2, step + 1, by omega, by omega, by omega, ?_, ?_⟩
    · simp only [net, pt, FinNet.toNetwork, Finset.mem_coe]
      rw [← congrArg Prod.fst hEq, ← congrArg Prod.snd hEq]; dsimp only
      rw [ite_eq_right (Nat.ne_of_lt hm), ite_eq_left rfl]
      exact FinNet.mem_extend_of_mem _ _ _
        (Finset.mem_insert_of_mem (hPt step m)) (Finset.mem_insert_self _ _)
        (FinNet.mem_extend_left _ (hPt step m) _)
    · simp only [net, pt, FinNet.toNetwork, Finset.mem_coe]
      rw [← congrArg Prod.fst hEq, ← congrArg Prod.snd hEq]; dsimp only
      rw [ite_eq_left rfl, ite_eq_right (Nat.ne_of_lt hk)]
      exact FinNet.mem_extend_left _ (Finset.mem_insert_self _ _) _

private noncomputable def pairRepOfFairPlay {a b : A} (W : FairPlayWitness (A := A) a b) :
    PairRepData A a b := by
  let lim (m k : ℕ) : Set A :=
    {c : A | ∃ step, m < step + 2 ∧ k < step + 2 ∧
      c ∈ (W.net step).label (W.pt step m) (W.pt step k)}
  have hLimCons : ∀ m k c, c ∈ lim m k → ~c ∉ lim k m := by
    rintro m k c ⟨s₁, hm₁, hk₁, hc₁⟩ ⟨s₂, hk₂, hm₂, hc₂⟩
    exact (Network.isConsistent_iff _).mp (W.cons (max s₁ s₂)) _ _ c
      (W.mono_le (le_max_left s₁ s₂) hm₁ hk₁ hc₁)
      (W.mono_le (le_max_right s₁ s₂) hk₂ hm₂ hc₂)
  have hLimOne : ∀ m, (1 : A) ∈ lim m m := fun m ↦ ⟨m, by omega, by omega, (W.net m).one_mem _⟩
  have hLimTop : ∀ m k, (⊤ : A) ∈ lim m k :=
    fun m k ↦ ⟨max m k, by omega, by omega, (W.net (max m k)).top_mem _ _⟩
  have hLimComp : ∀ {m k r c d}, c ∈ lim m k → d ∈ lim k r → c * d ∈ lim m r :=
    fun hc hd ↦ W.fair_comp _ _ _ _ _ hc hd
  have hLimJoin : ∀ {m k c d e}, c ∈ lim m k → c ≤ d ⊔ e → d ∈ lim m k ∨ e ∈ lim m k := by
    intro m k c d e hc hle
    obtain ⟨s, hm, hk, h | h⟩ := W.fair_join m k c d e hc hle
    exacts [Or.inl ⟨s, hm, hk, h⟩, Or.inr ⟨s, hm, hk, h⟩]
  let rel : ℕ → ℕ → Prop := fun m k ↦ (1 : A) ∈ lim m k ∧ (1 : A) ∈ lim k m
  let st : Setoid ℕ :=
    { r := rel
      iseqv :=
        { refl := fun m ↦ ⟨hLimOne m, hLimOne m⟩
          symm := fun h ↦ ⟨h.2, h.1⟩
          trans := fun h₁ h₂ ↦
            ⟨by simpa [CyclicInvolutiveUnitalDLatticeMagma.one_mul] using hLimComp h₁.1 h₂.1,
             by simpa [CyclicInvolutiveUnitalDLatticeMagma.one_mul] using hLimComp h₂.2 h₁.2⟩ } }
  have hClassInv : ∀ {m m' k k' c}, rel m m' → rel k k' → c ∈ lim m k → c ∈ lim m' k' :=
    fun hm hk hc ↦ by
      simpa [CyclicInvolutiveUnitalDLatticeMagma.one_mul,
        CyclicInvolutiveUnitalDLatticeMagma.mul_one] using hLimComp hm.2 (hLimComp hc hk.1)
  let Q := Quotient st
  let instPO : PartialOrder Q :=
    { le := Quotient.lift₂ (fun m k ↦ (1 : A) ∈ lim m k) (fun _ _ _ _ hm hk ↦
        propext ⟨fun h ↦ hClassInv hm hk h, fun h ↦ hClassInv (st.symm hm) (st.symm hk) h⟩)
      le_refl := Quotient.ind fun m ↦ hLimOne m
      le_trans := Quotient.ind fun m ↦ Quotient.ind fun k ↦ Quotient.ind fun r h₁ h₂ ↦ by
        change (1 : A) ∈ lim m r
        simpa [CyclicInvolutiveUnitalDLatticeMagma.one_mul] using hLimComp h₁ h₂
      le_antisymm := Quotient.ind fun m ↦ Quotient.ind fun k h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩ }
  let hRel (c : A) : WeakeningRel Q :=
    { carrier := {p : Q × Q | Quotient.liftOn₂ p.1 p.2 (fun m k ↦ c ∈ lim m k) (fun _ _ _ _ hm hk ↦
        propext ⟨fun h ↦ hClassInv hm hk h, fun h ↦ hClassInv (st.symm hm) (st.symm hk) h⟩)}
      isWeakening := by
        rw [isWeakeningRelation_def]
        rintro ⟨x'⟩ ⟨x⟩ ⟨y⟩ ⟨y'⟩ hx hxy hy
        change c ∈ lim x' y'
        simpa [CyclicInvolutiveUnitalDLatticeMagma.one_mul,
          CyclicInvolutiveUnitalDLatticeMagma.mul_one] using hLimComp hx (hLimComp hxy hy) }
  have hInitA : a ∈ lim 0 1 := ⟨0, by omega, by omega, W.init_a⟩
  have hInitNb : ~b ∈ lim 1 0 := ⟨0, by omega, by omega, W.init_b⟩
  let hom : Hom A (WeakeningRel Q) :=
    { toFun := hRel
      map_inf' := fun c d ↦ by
        ext ⟨⟨m⟩, ⟨k⟩⟩; change c ⊓ d ∈ lim m k ↔ c ∈ lim m k ∧ d ∈ lim m k
        refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hc, hd⟩ ↦ ?_⟩
        · rcases hLimJoin h (inf_le_left.trans le_sup_left) with h1 | h1 <;> exact h1
        · rcases hLimJoin h (inf_le_right.trans le_sup_left) with h1 | h1 <;> exact h1
        · by_contra hncd
          rcases W.fair_inv m k (c ⊓ d) with ⟨s, hm, hk, hcd | hncd'⟩
          · exact hncd ⟨s, hm, hk, hcd⟩
          · have hdm : ~(c ⊓ d) ∈ lim k m := ⟨s, hk, hm, hncd'⟩
            rw [tilde_inf] at hdm
            rcases hLimJoin hdm le_rfl with hnc | hnd
            exacts [hLimCons m k c hc hnc, hLimCons m k d hd hnd]
      map_sup' := fun c d ↦ by
        ext ⟨⟨m⟩, ⟨k⟩⟩; change c ⊔ d ∈ lim m k ↔ c ∈ lim m k ∨ d ∈ lim m k
        refine ⟨fun h ↦ hLimJoin h le_rfl, ?_⟩
        rintro (hc | hd)
        · rcases hLimJoin hc (le_sup_left.trans le_sup_left) with h | h <;> exact h
        · rcases hLimJoin hd (le_sup_right.trans le_sup_left) with h | h <;> exact h
      map_bot' := by
        ext ⟨⟨m⟩, ⟨k⟩⟩
        change (⊥ : A) ∈ lim m k ↔ False
        simp only [iff_false]
        intro hbot
        have h01 : (⊥ : A) ∈ lim 0 1 := by
          simpa using hLimComp (hLimTop 0 m) (hLimComp hbot (hLimTop k 1))
        have hb01 : b ∈ lim 0 1 := by
          rcases hLimJoin h01 (bot_le.trans le_sup_left) with hb | hb <;> exact hb
        exact hLimCons 0 1 b hb01 hInitNb
      map_top' := by
        ext ⟨⟨m⟩, ⟨k⟩⟩
        change (⊤ : A) ∈ lim m k ↔ True
        exact iff_true_intro (hLimTop m k)
      map_mul' := fun c d ↦ by
        ext ⟨⟨m⟩, ⟨k⟩⟩
        simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_mul]
        refine ⟨fun hcd ↦ ?_, fun ⟨z, hc, hd⟩ ↦ ?_⟩
        · obtain ⟨w, s, hm, hw, hk, hc, hd⟩ := W.fair_wit m k (c * d) c d hcd rfl
          exact ⟨Quotient.mk st w, ⟨s, hm, hw, hc⟩, ⟨s, hw, hk, hd⟩⟩
        · obtain ⟨w⟩ := z
          exact hLimComp hc hd
      map_one' := by
        ext ⟨⟨m⟩, ⟨k⟩⟩
        simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_one]
        exact Iff.rfl
      map_tilde' := fun c ↦ by
        ext ⟨⟨m⟩, ⟨k⟩⟩
        simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_tilde]
        change ~c ∈ lim m k ↔ c ∉ lim k m
        refine ⟨fun hnc hc ↦ hLimCons k m c hc hnc, fun hnc ↦ ?_⟩
        rcases W.fair_inv k m c with ⟨s, hk, hm, hc | hnc'⟩
        exacts [False.elim (hnc ⟨s, hk, hm, hc⟩), ⟨s, hm, hk, hnc'⟩] }
  exact ⟨Q, instPO, hom, ⟨Quotient.mk st 0, Quotient.mk st 1, hInitA,
    fun hb ↦ hLimCons 0 1 b hb hInitNb⟩⟩

end MainCompleteness

/-- $\mathcal{A}$ belongs to $\mathsf{RwkRA} = \mathbb{SP}\{\mathbf{wk}(X, \le)\}$
(`main.tex:80-82`), i.e., admits a family of homomorphisms into full weakening relation algebras
$\mathbf{wk}(X_i, \le)$ separating distinct elements of $\mathcal{A}$. -/
def IsSubdirectWeakeningRep (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] : Prop :=
  ∃ (I : Type u) (X : I → Type u) (_ : ∀ i, PartialOrder (X i))
    (h : ∀ i, Hom A (WeakeningRel (X i))),
    ∀ a b : A, (∀ i, h i a = h i b) → a = b

/-- Definitional unfolding of `IsSubdirectWeakeningRep`. -/
theorem isSubdirectWeakeningRep_def (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    IsSubdirectWeakeningRep A =
      ∃ (I : Type u) (X : I → Type u) (_ : ∀ i, PartialOrder (X i))
        (h : ∀ i, Hom A (WeakeningRel (X i))),
        ∀ a b : A, (∀ i, h i a = h i b) → a = b := by
  unfold IsSubdirectWeakeningRep
  rfl

/-- Characterization of `IsSubdirectWeakeningRep`. -/
theorem isSubdirectWeakeningRep_iff (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    IsSubdirectWeakeningRep A ↔
      ∃ (I : Type u) (X : I → Type u) (_ : ∀ i, PartialOrder (X i))
        (h : ∀ i, Hom A (WeakeningRel (X i))),
        ∀ a b : A, (∀ i, h i a = h i b) → a = b :=
  Iff.rfl

section CompletenessTheorems

variable {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]

/-- Every single-poset representation in the sense of `IsRepresentable` gives a subdirect
weakening representation. -/
theorem IsRepresentable.toSubdirectWeakeningRep (hRep : IsRepresentable A) :
    IsSubdirectWeakeningRep A := by
  obtain ⟨X, instPO, h, hh⟩ := hRep
  exact ⟨PUnit, fun _ ↦ X, fun _ ↦ instPO, fun _ ↦ h, fun _ _ hab ↦ hh.injective (hab PUnit.unit)⟩

/-- Forward direction of Proposition 1 (`prop:repgame`, `main.tex:163-169`):
if $\mathcal{A} \in \mathsf{RwkRA}$, then $\exists$ has a winning strategy for
$\Gamma_\omega(\mathcal{A})$. -/
theorem isSubdirectWeakeningRep_imp_existsWinsRepGame_omega
    (hRep : IsSubdirectWeakeningRep A) : ExistsWinsRepGame A ⊤ := by
  obtain ⟨I, X, instPO, h, hinj⟩ := hRep
  rw [existsWinsRepGame_iff]
  intro a b hab
  have hne : a ⊓ b ≠ a := fun hEq ↦ hab (inf_eq_left.mp hEq)
  have hex : ∃ i : I, h i (a ⊓ b) ≠ h i a := by
    by_contra hAll
    push Not at hAll
    exact hne (hinj _ _ hAll)
  obtain ⟨i, hiNe⟩ := hex
  let instPOi := instPO i
  have hiNotLe : ¬((h i a : WeakeningRel (X i)) ≤ h i b) := fun hle ↦ by
    apply hiNe
    rw [(h i).map_inf]
    exact inf_eq_left.mpr hle
  obtain ⟨x₀, y₀, hxa, hxb⟩ : ∃ x y : X i, (x, y) ∈ h i a ∧ (x, y) ∉ h i b := by
    by_contra hAll
    push Not at hAll
    exact hiNotLe fun p hp ↦ hAll p.1 p.2 hp
  let M : Network A :=
    { nodes := ULift.{u} (X i)
      label := fun x y ↦ {c : A | (x.down, y.down) ∈ h i c}
      one_mem := fun x ↦ by
        change (x.down, x.down) ∈ h i 1
        rw [(h i).map_one, WeakeningRel.mem_one]
      top_mem := fun x y ↦ by
        change (x.down, y.down) ∈ h i ⊤
        rw [(h i).map_top]
        exact Set.mem_univ _ }
  have hCons : M.IsConsistent := by
    rw [Network.isConsistent_iff]
    intro x y c hc hnc
    change (y.down, x.down) ∈ h i (~c) at hnc
    rw [(h i).map_tilde, WeakeningRel.mem_tilde] at hnc
    exact hnc hc
  have hWin : ExistsWinsFromInf A M := by
    rw [existsWinsFromInf_iff]
    refine ⟨fun N ↦ N = M, rfl, ?_⟩
    rintro _ rfl
    rw [repGameStep_iff]
    refine ⟨hCons, ?_, ?_, ?_, ?_⟩
    · intro x y c d e hc hle
      have hcd : (x.down, y.down) ∈ h i (d ⊔ e) := (h i).monotone hle hc
      rw [(h i).map_sup, WeakeningRel.mem_sup] at hcd
      rcases hcd with hd | he
      exacts [⟨M, Network.PrenetworkHom.id M, Or.inl hd, rfl⟩,
        ⟨M, Network.PrenetworkHom.id M, Or.inr he, rfl⟩]
    · intro x y c d hd
      by_cases hMem : (x.down, y.down) ∈ h i c
      · exact ⟨M, Network.PrenetworkHom.id M, Or.inl hMem, rfl⟩
      · refine ⟨M, Network.PrenetworkHom.id M, Or.inr ?_, rfl⟩
        change (y.down, x.down) ∈ h i d
        rw [hd, (h i).map_tilde, WeakeningRel.mem_tilde]
        exact hMem
    · intro x y z c d hc hd
      refine ⟨M, Network.PrenetworkHom.id M, ?_, rfl⟩
      change (x.down, z.down) ∈ h i (c * d)
      rw [(h i).map_mul, WeakeningRel.mem_mul]
      exact ⟨y.down, hc, hd⟩
    · intro x y c d e hc heq
      have hde : (x.down, y.down) ∈ h i (d * e) := by rw [← heq]; exact hc
      rw [(h i).map_mul, WeakeningRel.mem_mul] at hde
      obtain ⟨z, hxd, hzy⟩ := hde
      exact ⟨M, Network.PrenetworkHom.id M, ⟨z⟩, hxd, hzy, rfl⟩
  refine ⟨M, ⟨x₀⟩, ⟨y₀⟩, hxa, ?_, (existsWinsFrom_top M).mpr hWin⟩
  change (y₀, x₀) ∈ h i (~b)
  rw [(h i).map_tilde, WeakeningRel.mem_tilde]
  exact hxb

@[instance_reducible]
private def uliftPartialOrder (X : Type*) [PartialOrder X] : PartialOrder (ULift.{u} X) where
  le x y := x.down ≤ y.down
  lt x y := x.down < y.down
  le_refl x := le_refl x.down
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := congrArg ULift.up (le_antisymm h1 h2)

private def uliftWeakeningHom {B : Type u} [CyclicInvolutiveUnitalDLatticeMagma B]
    {X : Type*} [PartialOrder X] (h : Hom B (WeakeningRel X)) :
    @Hom B (WeakeningRel (ULift.{u} X)) _
      (@WeakeningRel.instCyclicInvolutiveUnitalDLatticeMagma (ULift.{u} X)
        (uliftPartialOrder X)) where
  toFun b :=
    { carrier := {q | (q.1.down, q.2.down) ∈ h b}
      isWeakening := by
        rw [isWeakeningRelation_def]
        exact fun _ _ _ _ h₁ hmem h₂ ↦ (h b).weakening h₁ hmem h₂ }
  map_inf' c d := by
    ext ⟨⟨x⟩, ⟨y⟩⟩
    change (x, y) ∈ h (c ⊓ d) ↔ (x, y) ∈ h c ∧ (x, y) ∈ h d
    simp [WeakeningRel.mem_inf]
  map_sup' c d := by
    ext ⟨⟨x⟩, ⟨y⟩⟩
    change (x, y) ∈ h (c ⊔ d) ↔ (x, y) ∈ h c ∨ (x, y) ∈ h d
    simp [WeakeningRel.mem_sup]
  map_bot' := by
    ext ⟨⟨x⟩, ⟨y⟩⟩
    change (x, y) ∈ h ⊥ ↔ False
    simp [WeakeningRel.mem_bot]
  map_top' := by
    ext ⟨⟨x⟩, ⟨y⟩⟩
    change (x, y) ∈ h ⊤ ↔ True
    simp [WeakeningRel.mem_top]
  map_mul' c d := by
    ext ⟨⟨x⟩, ⟨y⟩⟩
    simp only [WeakeningRel.mem_carrier,
      @WeakeningRel.mem_mul (ULift.{u} X) (uliftPartialOrder X), h.map_mul, WeakeningRel.mem_mul]
    exact ⟨fun ⟨z, hx, hy⟩ ↦ ⟨⟨z⟩, hx, hy⟩, fun ⟨⟨z⟩, hx, hy⟩ ↦ ⟨z, hx, hy⟩⟩
  map_one' := by
    ext ⟨⟨x⟩, ⟨y⟩⟩
    simp only [WeakeningRel.mem_carrier,
      @WeakeningRel.mem_one (ULift.{u} X) (uliftPartialOrder X), h.map_one, WeakeningRel.mem_one]
    rfl
  map_tilde' c := by
    ext ⟨⟨x⟩, ⟨y⟩⟩
    simp only [WeakeningRel.mem_carrier,
      @WeakeningRel.mem_tilde (ULift.{u} X) (uliftPartialOrder X), h.map_tilde,
      WeakeningRel.mem_tilde]
    exact Iff.rfl

private theorem isSubdirectWeakeningRep_of_forall_pairRep
    (hPair : ∀ a b : A, ¬(a ≤ b) → Nonempty (PairRepData A a b)) : IsSubdirectWeakeningRep A := by
  classical
  let Idx := {p : A × A // ¬(p.1 ≤ p.2)}
  let D : ∀ p : Idx, PairRepData A p.1.1 p.1.2 := fun p ↦ Classical.choice (hPair p.1.1 p.1.2 p.2)
  let homP := fun p : Idx ↦ @uliftWeakeningHom A _ _ (D p).instPO (D p).hom
  refine ⟨Idx, fun p ↦ ULift.{u} (D p).carrier,
    fun p ↦ @uliftPartialOrder (D p).carrier (D p).instPO, homP, ?_⟩
  intro a b hab
  apply le_antisymm
  · by_contra hnab
    let p : Idx := ⟨(a, b), hnab⟩
    obtain ⟨x, y, hxa, hxb⟩ := (D p).disc
    have heq : (ULift.up x, ULift.up y) ∈ (homP p).toFun a ↔
        (ULift.up x, ULift.up y) ∈ (homP p).toFun b := by rw [hab p]
    exact hxb (heq.mp hxa)
  · by_contra hnba
    let p : Idx := ⟨(b, a), hnba⟩
    obtain ⟨x, y, hxb, hxa⟩ := (D p).disc
    have heq : (ULift.up x, ULift.up y) ∈ (homP p).toFun a ↔
        (ULift.up x, ULift.up y) ∈ (homP p).toFun b := by rw [hab p]
    exact hxa (heq.mpr hxb)

/-- Finite-horizon completeness for countable algebras: if $\exists$ has a winning strategy in
$\Gamma_n(\mathcal{A})$ for every $n < \omega$, then countable $\mathcal{A}$ belongs to
$\mathsf{RwkRA}$. -/
theorem existsWinsRepGame_forall_nat_imp_isSubdirectWeakeningRep_countable [Countable A]
    (hFin : ∀ n : ℕ, ExistsWinsRepGame A n) : IsSubdirectWeakeningRep A :=
  isSubdirectWeakeningRep_of_forall_pairRep fun _ _ hab ↦
    ⟨pairRepOfFairPlay (buildFairPlayFromFinite hFin hab)⟩

/-- Backward direction of Proposition 1 for countable algebras (`main.tex:170-185`). -/
theorem existsWinsRepGame_omega_imp_isSubdirectWeakeningRep_countable [Countable A]
    (hWin : ExistsWinsRepGame A ⊤) : IsSubdirectWeakeningRep A :=
  existsWinsRepGame_forall_nat_imp_isSubdirectWeakeningRep_countable
    fun n ↦ ExistsWinsRepGame.of_inf n hWin

end CompletenessTheorems

end GameCompleteness

end Papers.arxiv_2301_02213
