module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Victoria Gould, Craig Miller,
   Thomas Quinn‐Gregson, Nik Ruškuc, "On the diameter of semigroups of transformations and
   partitions", arXiv:2310.07655, https://arxiv.org/abs/2310.07655, DOI:
   https://doi.org/10.1112/jlms.12944. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07655.SurjectiveLeftDiameter

/-!
# Partition Monoids, Partial Brauer Monoids, and Master Table 1 Summary

This module formalizes Section 5 (`\label{sec:partition}`, `main.tex:1332-1442`) and the complete
master summary of Table 1 (`\label{table:results}`, `main.tex:128-159`) of `arXiv:2310.07655`,
together with concrete non-degenerate witnesses on `ℕ` and `Set ℕ`:

- The partition monoid `PartitionMonoid X` ($\mathcal{P}_X$) of set partitions of $X \oplus X$
  (`Sum.inl` representing upper vertices $X$ and `Sum.inr` representing lower vertices $X'$),
  constructed via the three-row product graph $\Pi(\alpha, \beta)$ on `RowVertex X` with identity
  $\{\{x, x'\} : x \in X\}$ and upside-down involution `star` (`StarMul`).
- The partial Brauer monoid `partialBrauerSubmonoid X` ($\mathcal{PB}_X$) consisting of all
  partitions in $\mathcal{P}_X$ whose blocks have cardinality at most `2`.
- Theorem `\label{thm:P_X}` (`partitionMonoid_diagonalActs_and_diameters`,
  `partialBrauerSubmonoid_diagonalActs_and_diameters`): for every infinite set `X`, both the
  diagonal right act and the diagonal left act of $\mathcal{P}_X$ and $\mathcal{PB}_X$ are
  monogenic, and consequently $D_r(\mathcal{P}_X) = D_l(\mathcal{P}_X) = D_r(\mathcal{PB}_X) =
  D_l(\mathcal{PB}_X) = 1$.
- Complete Table 1 summary and concrete non-degenerate witnesses on
  `X = ℕ` and `X = Set ℕ` (`q = ℵ₀ < #(Set ℕ)`).

## Source correspondence

- `main.tex` (`arXiv:2310.07655`):
  - Section 5 (`main.tex:1337-1344`): `PartitionMonoid`, `RowVertex`, `prodGraphStep`,
    `instMonoidPartitionMonoid`, `instStarMulPartitionMonoid`, `IsPartialBrauer`,
    `partialBrauerSubmonoid`.
  - `\label{thm:P_X}` (`main.tex:1413-1442`): `partitionMonoid_diagonalActs_and_diameters`,
    `partialBrauerSubmonoid_diagonalActs_and_diameters`.
  - `\label{table:results}` (`main.tex:128-159`): `table1_master_diameters`,
    `table1_witness_nat`, `table1_witness_set_nat_strict_q`.

## Formalization Notes

None in Section 5 or Table 1.
-/

@[expose] public section

namespace Papers.arxiv_2310_07655

open Cardinal Semigroup InverseSemigroup

universe u

/-! ### Partition Monoid $\mathcal{P}_X$ and Three-Row Product Graph $\Pi(\alpha, \beta)$ -/

/-- The partition monoid $\mathcal{P}_X$ of set partitions of $X \sqcup X'$ (`X ⊕ X`, where
`Sum.inl x` is the upper vertex $x \in X$ and `Sum.inr x` is the lower vertex $x' \in X'$,
`main.tex:1337-1342`). -/
@[ext]
structure PartitionMonoid (X : Type u) where
  /-- Underlying equivalence relation on `X ⊕ X`. -/
  toSetoid : Setoid (X ⊕ X)

namespace PartitionMonoid

/-- Two vertices `u, v : X ⊕ X` lie in the same block of `α : PartitionMonoid X`. -/
def Rel {X : Type u} (α : PartitionMonoid X) (u v : X ⊕ X) : Prop :=
  α.toSetoid.r u v

theorem rel_refl {X : Type u} (α : PartitionMonoid X) (u : X ⊕ X) : α.Rel u u :=
  α.toSetoid.iseqv.refl u

theorem rel_symm {X : Type u} {α : PartitionMonoid X} {u v : X ⊕ X} (h : α.Rel u v) :
    α.Rel v u :=
  α.toSetoid.iseqv.symm h

theorem rel_trans {X : Type u} {α : PartitionMonoid X} {u v w : X ⊕ X}
    (h1 : α.Rel u v) (h2 : α.Rel v w) : α.Rel u w :=
  α.toSetoid.iseqv.trans h1 h2

theorem ext_rel {X : Type u} {α β : PartitionMonoid X}
    (h : ∀ u v : X ⊕ X, α.Rel u v ↔ β.Rel u v) : α = β :=
  PartitionMonoid.ext (Setoid.ext h)

/-- The set of blocks (equivalence classes) of `α : PartitionMonoid X` (`main.tex:1337`). -/
def blocks {X : Type u} (α : PartitionMonoid X) : Set (Set (X ⊕ X)) :=
  { B : Set (X ⊕ X) | ∃ u : X ⊕ X, B = { w : X ⊕ X | α.Rel u w } }

/-- The blocks of `α : PartitionMonoid X` are nonempty, pairwise disjoint, and cover `X ⊕ X`. -/
theorem isPartition_blocks {X : Type u} (α : PartitionMonoid X) :
    (∀ B ∈ α.blocks, B.Nonempty) ∧
    (∀ B₁ ∈ α.blocks, ∀ B₂ ∈ α.blocks, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    (⋃ B ∈ α.blocks, B) = Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨u, α.rel_refl u⟩
  · rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ hne
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    apply hne
    ext z
    exact ⟨fun hz ↦ rel_trans hw₂ (rel_trans (rel_symm hw₁) hz),
      fun hz ↦ rel_trans hw₁ (rel_trans (rel_symm hw₂) hz)⟩
  · exact Set.eq_univ_of_forall fun u ↦
      Set.mem_iUnion₂.mpr ⟨{ w | α.Rel u w }, ⟨u, rfl⟩, α.rel_refl u⟩

/-- `PartitionMonoid.blocks` is injective: a partition is uniquely determined by its set of
blocks. -/
theorem blocks_injective (X : Type u) : Function.Injective (blocks (X := X)) := by
  intro α β h
  refine ext_rel fun u v ↦ ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
  · have hmem : { w : X ⊕ X | α.Rel u w } ∈ β.blocks := h ▸ ⟨u, rfl⟩
    obtain ⟨z, hz⟩ := hmem
    have hu_z : β.Rel z u := by
      have : u ∈ { w : X ⊕ X | β.Rel z w } := hz ▸ α.rel_refl u
      exact this
    have hv_z : β.Rel z v := by
      have : v ∈ { w : X ⊕ X | β.Rel z w } := hz ▸ huv
      exact this
    exact rel_trans (rel_symm hu_z) hv_z
  · have hmem : { w : X ⊕ X | β.Rel u w } ∈ α.blocks := h.symm ▸ ⟨u, rfl⟩
    obtain ⟨z, hz⟩ := hmem
    have hu_z : α.Rel z u := by
      have : u ∈ { w : X ⊕ X | α.Rel z w } := hz ▸ β.rel_refl u
      exact this
    have hv_z : α.Rel z v := by
      have : v ∈ { w : X ⊕ X | α.Rel z w } := hz ▸ huv
      exact this
    exact rel_trans (rel_symm hu_z) hv_z

/-- Upside-down involution $\alpha \mapsto \alpha^*$ swapping upper (`Sum.inl`) and lower
(`Sum.inr`) vertices (`main.tex:1418`). -/
instance instStar (X : Type u) : Star (PartitionMonoid X) where
  star α :=
    { toSetoid :=
      { r := fun u v ↦ α.Rel u.swap v.swap
        iseqv := ⟨fun u ↦ α.rel_refl u.swap, fun h ↦ rel_symm h, fun h1 h2 ↦ rel_trans h1 h2⟩ } }

@[simp] theorem rel_star_iff {X : Type u} (α : PartitionMonoid X) (u v : X ⊕ X) :
    (star α).Rel u v ↔ α.Rel u.swap v.swap := Iff.rfl

instance instInvolutiveStar (X : Type u) : InvolutiveStar (PartitionMonoid X) where
  star_involutive α := ext_rel fun u v ↦ by simp [rel_star_iff, Sum.swap_swap]

/-- Vertices $X \sqcup X'' \sqcup X'$ of the three-row product graph $\Pi(\alpha, \beta)$
(`main.tex:1340`). -/
inductive RowVertex (X : Type u) : Type u
  | top : X → RowVertex X
  | mid : X → RowVertex X
  | bot : X → RowVertex X

/-- Embedding $\alpha_\downarrow : X \oplus X \to X \sqcup X''$ (`main.tex:1340`). -/
def embedDown {X : Type u} : X ⊕ X → RowVertex X
  | Sum.inl x => .top x
  | Sum.inr x => .mid x

/-- Embedding $\beta^\uparrow : X \oplus X \to X'' \sqcup X'$ (`main.tex:1340`). -/
def embedUp {X : Type u} : X ⊕ X → RowVertex X
  | Sum.inl x => .mid x
  | Sum.inr x => .bot x

/-- Outer boundary inclusion $X \oplus X \to X \sqcup X'$ (`main.tex:1341`). -/
def embedOuter {X : Type u} : X ⊕ X → RowVertex X
  | Sum.inl x => .top x
  | Sum.inr x => .bot x

theorem embedDown_injective (X : Type u) : Function.Injective (embedDown (X := X)) := by
  rintro (x | x) (y | y) h <;> cases h <;> rfl

theorem embedUp_injective (X : Type u) : Function.Injective (embedUp (X := X)) := by
  rintro (x | x) (y | y) h <;> cases h <;> rfl

theorem embedOuter_injective (X : Type u) : Function.Injective (embedOuter (X := X)) := by
  rintro (x | x) (y | y) h <;> cases h <;> rfl

/-- Single-step adjacency in the product graph $\Pi(\alpha, \beta)$ (`main.tex:1340`). -/
def prodGraphStep {X : Type u} (α β : PartitionMonoid X) (p q : RowVertex X) : Prop :=
  (∃ u v : X ⊕ X, embedDown u = p ∧ embedDown v = q ∧ α.Rel u v) ∨
  (∃ u v : X ⊕ X, embedUp u = p ∧ embedUp v = q ∧ β.Rel u v)

/-- Connectedness in the product graph $\Pi(\alpha, \beta)$ (`main.tex:1341`). -/
abbrev prodConn {X : Type u} (α β : PartitionMonoid X) : RowVertex X → RowVertex X → Prop :=
  Relation.EqvGen (prodGraphStep α β)

instance instMul (X : Type u) : Mul (PartitionMonoid X) where
  mul α β :=
    { toSetoid :=
      { r := fun u v ↦ prodConn α β (embedOuter u) (embedOuter v)
        iseqv :=
          ⟨fun _ ↦ Relation.EqvGen.refl _,
           fun h ↦ Relation.EqvGen.symm _ _ h,
           fun h1 h2 ↦ Relation.EqvGen.trans _ _ _ h1 h2⟩ } }

theorem rel_mul_iff {X : Type u} (α β : PartitionMonoid X) (u v : X ⊕ X) :
    (α * β).Rel u v ↔ prodConn α β (embedOuter u) (embedOuter v) := Iff.rfl

/-- Identity partition $\{\{x, x'\} : x \in X\}$ (`main.tex:1341`). -/
instance instOne (X : Type u) : One (PartitionMonoid X) where
  one := { toSetoid := Setoid.ker (Sum.elim id id) }

@[simp] theorem rel_one_iff {X : Type u} (u v : X ⊕ X) :
    (1 : PartitionMonoid X).Rel u v ↔ Sum.elim id id u = Sum.elim id id v := Iff.rfl

private def flipRow {X : Type u} : RowVertex X → RowVertex X
  | .top x => .bot x
  | .mid x => .mid x
  | .bot x => .top x

private lemma flipRow_flipRow {X : Type u} (p : RowVertex X) : flipRow (flipRow p) = p := by
  cases p <;> rfl

private lemma flipRow_embedOuter {X : Type u} (u : X ⊕ X) :
    flipRow (embedOuter u) = embedOuter u.swap := by
  cases u <;> rfl

private lemma flipRow_embedDown {X : Type u} (u : X ⊕ X) :
    flipRow (embedDown u) = embedUp u.swap := by
  cases u <;> rfl

private lemma flipRow_embedUp {X : Type u} (u : X ⊕ X) :
    flipRow (embedUp u) = embedDown u.swap := by
  cases u <;> rfl

private lemma prodConn_flipRow {X : Type u} {α β : PartitionMonoid X} {p q : RowVertex X}
    (h : prodConn α β p q) : prodConn (star β) (star α) (flipRow p) (flipRow q) := by
  induction h with
  | rel a b hs =>
    refine Relation.EqvGen.rel _ _ ?_
    rcases hs with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
    · refine Or.inr ⟨u.swap, v.swap, (flipRow_embedDown u).symm, (flipRow_embedDown v).symm, ?_⟩
      simpa [Sum.swap_swap] using huv
    · refine Or.inl ⟨u.swap, v.swap, (flipRow_embedUp u).symm, (flipRow_embedUp v).symm, ?_⟩
      simpa [Sum.swap_swap] using huv
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem star_mul_partition {X : Type u} (α β : PartitionMonoid X) :
    star (α * β) = star β * star α := by
  refine ext_rel fun u v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := prodConn_flipRow h
    rwa [flipRow_embedOuter, flipRow_embedOuter, Sum.swap_swap, Sum.swap_swap] at h'
  · have h' := prodConn_flipRow h
    rw [star_star, star_star, flipRow_embedOuter, flipRow_embedOuter] at h'
    exact h'

theorem star_one_partition (X : Type u) : star (1 : PartitionMonoid X) = 1 := by
  refine ext_rel fun u v ↦ ?_
  cases u <;> cases v <;> rfl

theorem one_mul_partition {X : Type u} (α : PartitionMonoid X) : 1 * α = α := by
  let collapse : RowVertex X → X ⊕ X
    | .top x => .inl x
    | .mid x => .inl x
    | .bot x => .inr x
  have hstep : ∀ {p q : RowVertex X}, prodGraphStep 1 α p q → α.Rel (collapse p) (collapse q) := by
    rintro _ _ (⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩)
    · cases u <;> cases v <;>
        (simp only [rel_one_iff, Sum.elim_inl, Sum.elim_inr, id_eq] at huv; subst huv;
         exact α.rel_refl _)
    · cases u <;> cases v <;> exact huv
  refine ext_rel fun u v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hinv : ∀ {p q : RowVertex X}, prodConn 1 α p q → α.Rel (collapse p) (collapse q) := by
      intro p q hc
      induction hc with
      | rel _ _ hs => exact hstep hs
      | refl _ => exact α.rel_refl _
      | symm _ _ _ ih => exact rel_symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact rel_trans ih1 ih2
    have hres := hinv h
    cases u <;> cases v <;> exact hres
  · have hlink : ∀ w : X ⊕ X, prodConn 1 α (embedOuter w) (embedUp w) := by
      rintro (x | x)
      · exact Relation.EqvGen.rel _ _ (Or.inl ⟨.inl x, .inr x, rfl, rfl, rfl⟩)
      · exact Relation.EqvGen.refl _
    exact Relation.EqvGen.trans _ _ _ (hlink u)
      (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (Or.inr ⟨u, v, rfl, rfl, h⟩))
        (Relation.EqvGen.symm _ _ (hlink v)))

theorem mul_one_partition {X : Type u} (α : PartitionMonoid X) : α * 1 = α := by
  calc α * 1 = star (star (α * 1)) := (star_star _).symm
    _ = star (1 * star α) := by rw [star_mul_partition, star_one_partition]
    _ = star (star α) := by rw [one_mul_partition]
    _ = α := star_star α

private lemma eqvGen_to_reflTransGen_of_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ {x y}, r x y → r y x) {a b : α} (h : Relation.EqvGen r a b) :
    Relation.ReflTransGen r a b := by
  induction h with
  | rel _ _ hs => exact Relation.ReflTransGen.single hs
  | refl _ => exact Relation.ReflTransGen.refl
  | symm _ _ _ ih =>
    have hrev : ∀ {x y}, Relation.ReflTransGen r x y → Relation.ReflTransGen r y x := by
      intro x y hrt
      induction hrt with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs iht => exact (Relation.ReflTransGen.single (hsym hs)).trans iht
    exact hrev ih
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Four-row vertices $X \sqcup X^{(1)} \sqcup X^{(2)} \sqcup X'$ used to prove associativity of
$\mathcal{P}_X$. -/
private inductive Row4 (X : Type u) : Type u
  | r0 : X → Row4 X
  | r1 : X → Row4 X
  | r2 : X → Row4 X
  | r3 : X → Row4 X

private def emb01 {X : Type u} : X ⊕ X → Row4 X
  | .inl x => .r0 x
  | .inr x => .r1 x

private def emb12 {X : Type u} : X ⊕ X → Row4 X
  | .inl x => .r1 x
  | .inr x => .r2 x

private def emb23 {X : Type u} : X ⊕ X → Row4 X
  | .inl x => .r2 x
  | .inr x => .r3 x

private def outer4 {X : Type u} : X ⊕ X → Row4 X
  | .inl x => .r0 x
  | .inr x => .r3 x

private def fourStep {X : Type u} (α β γ : PartitionMonoid X) (p q : Row4 X) : Prop :=
  (∃ u v : X ⊕ X, emb01 u = p ∧ emb01 v = q ∧ α.Rel u v) ∨
  (∃ u v : X ⊕ X, emb12 u = p ∧ emb12 v = q ∧ β.Rel u v) ∨
  (∃ u v : X ⊕ X, emb23 u = p ∧ emb23 v = q ∧ γ.Rel u v)

private abbrev fourConn {X : Type u} (α β γ : PartitionMonoid X) : Row4 X → Row4 X → Prop :=
  Relation.EqvGen (fourStep α β γ)

private lemma fourStep_symm {X : Type u} {α β γ : PartitionMonoid X} {p q : Row4 X}
    (h : fourStep α β γ p q) : fourStep α β γ q p := by
  rcases h with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
  · exact Or.inl ⟨v, u, rfl, rfl, rel_symm huv⟩
  · exact Or.inr (Or.inl ⟨v, u, rfl, rfl, rel_symm huv⟩)
  · exact Or.inr (Or.inr ⟨v, u, rfl, rfl, rel_symm huv⟩)

private lemma mul_left_iff_fourConn {X : Type u} (α β γ : PartitionMonoid X) (u₀ w₀ : X ⊕ X) :
    ((α * β) * γ).Rel u₀ w₀ ↔ fourConn α β γ (outer4 u₀) (outer4 w₀) := by
  constructor
  · intro h
    let liftAB : RowVertex X → Row4 X
      | .top x => .r0 x
      | .mid x => .r1 x
      | .bot x => .r2 x
    have hAB : ∀ {p q : RowVertex X}, prodConn α β p q →
        fourConn α β γ (liftAB p) (liftAB q) := by
      intro p q hc
      induction hc with
      | rel _ _ hs =>
        rcases hs with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
        · refine Relation.EqvGen.rel _ _ (Or.inl ⟨u, v, ?_, ?_, huv⟩) <;>
            (cases u <;> cases v <;> rfl)
        · refine Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨u, v, ?_, ?_, huv⟩)) <;>
            (cases u <;> cases v <;> rfl)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    let liftOuter : RowVertex X → Row4 X
      | .top x => .r0 x
      | .mid x => .r2 x
      | .bot x => .r3 x
    have hAll : ∀ {p q : RowVertex X}, prodConn (α * β) γ p q →
        fourConn α β γ (liftOuter p) (liftOuter q) := by
      intro p q hc
      induction hc with
      | rel _ _ hs =>
        rcases hs with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
        · have hsub := hAB huv
          cases u <;> cases v <;> exact hsub
        · refine Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨u, v, ?_, ?_, huv⟩)) <;>
            (cases u <;> cases v <;> rfl)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hres := hAll h
    cases u₀ <;> cases w₀ <;> exact hres
  · intro h4
    let invProp : RowVertex X → Row4 X → Prop := fun q₀ p ↦
      match p with
      | .r0 x => prodConn (α * β) γ q₀ (.top x)
      | .r2 x => prodConn (α * β) γ q₀ (.mid x)
      | .r3 x => prodConn (α * β) γ q₀ (.bot x)
      | .r1 x => ∃ v : X ⊕ X, prodConn (α * β) γ q₀ (embedDown v) ∧
          prodConn α β (embedOuter v) (.mid x)
    have hstep_inv : ∀ {q₀ : RowVertex X} {p₁ p₂ : Row4 X},
        invProp q₀ p₁ → fourStep α β γ p₁ p₂ → invProp q₀ p₂ := by
      intro q₀ p₁ p₂ hp₁ hs
      rcases hs with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
      · cases u with
        | inl x =>
          cases v with
          | inl y =>
            have hab : (α * β).Rel (.inl x) (.inl y) :=
              Relation.EqvGen.rel _ _ (Or.inl ⟨.inl x, .inl y, rfl, rfl, huv⟩)
            exact Relation.EqvGen.trans _ _ _ hp₁
              (Relation.EqvGen.rel _ _ (Or.inl ⟨.inl x, .inl y, rfl, rfl, hab⟩))
          | inr y =>
            exact ⟨.inl x, hp₁,
              Relation.EqvGen.rel _ _ (Or.inl ⟨.inl x, .inr y, rfl, rfl, huv⟩)⟩
        | inr x =>
          obtain ⟨w, hqw, hwm⟩ := hp₁
          cases v with
          | inl y =>
            have hab : (α * β).Rel w (.inl y) :=
              Relation.EqvGen.trans _ _ _ hwm
                (Relation.EqvGen.rel _ _ (Or.inl ⟨.inr x, .inl y, rfl, rfl, huv⟩))
            exact Relation.EqvGen.trans _ _ _ hqw
              (Relation.EqvGen.rel _ _ (Or.inl ⟨w, .inl y, rfl, rfl, hab⟩))
          | inr y =>
            exact ⟨w, hqw, Relation.EqvGen.trans _ _ _ hwm
              (Relation.EqvGen.rel _ _ (Or.inl ⟨.inr x, .inr y, rfl, rfl, huv⟩))⟩
      · cases u with
        | inl x =>
          obtain ⟨w, hqw, hwm⟩ := hp₁
          cases v with
          | inl y =>
            exact ⟨w, hqw, Relation.EqvGen.trans _ _ _ hwm
              (Relation.EqvGen.rel _ _ (Or.inr ⟨.inl x, .inl y, rfl, rfl, huv⟩))⟩
          | inr y =>
            have hab : (α * β).Rel w (.inr y) :=
              Relation.EqvGen.trans _ _ _ hwm
                (Relation.EqvGen.rel _ _ (Or.inr ⟨.inl x, .inr y, rfl, rfl, huv⟩))
            exact Relation.EqvGen.trans _ _ _ hqw
              (Relation.EqvGen.rel _ _ (Or.inl ⟨w, .inr y, rfl, rfl, hab⟩))
        | inr x =>
          cases v with
          | inl y =>
            exact ⟨.inr x, hp₁,
              Relation.EqvGen.rel _ _ (Or.inr ⟨.inr x, .inl y, rfl, rfl, huv⟩)⟩
          | inr y =>
            have hab : (α * β).Rel (.inr x) (.inr y) :=
              Relation.EqvGen.rel _ _ (Or.inr ⟨.inr x, .inr y, rfl, rfl, huv⟩)
            exact Relation.EqvGen.trans _ _ _ hp₁
              (Relation.EqvGen.rel _ _ (Or.inl ⟨.inr x, .inr y, rfl, rfl, hab⟩))
      · cases u <;> cases v <;>
          exact Relation.EqvGen.trans _ _ _ hp₁
            (Relation.EqvGen.rel _ _ (Or.inr ⟨_, _, rfl, rfl, huv⟩))
    have hwalk : ∀ {p₁ p₂ : Row4 X}, Relation.ReflTransGen (fourStep α β γ) p₁ p₂ →
        invProp (embedOuter u₀) p₁ → invProp (embedOuter u₀) p₂ := by
      intro p₁ p₂ hrt
      induction hrt with
      | refl => exact id
      | tail _ hs iht => exact fun hq ↦ hstep_inv (iht hq) hs
    have hstart : invProp (embedOuter u₀) (outer4 u₀) := by
      cases u₀ <;> exact Relation.EqvGen.refl _
    have hend := hwalk (eqvGen_to_reflTransGen_of_symm fourStep_symm h4) hstart
    cases w₀ <;> exact hend

private def flip4 {X : Type u} : Row4 X → Row4 X
  | .r0 x => .r3 x
  | .r1 x => .r2 x
  | .r2 x => .r1 x
  | .r3 x => .r0 x

private lemma fourConn_flip4 {X : Type u} {α β γ : PartitionMonoid X} {p q : Row4 X}
    (h : fourConn α β γ p q) : fourConn (star γ) (star β) (star α) (flip4 p) (flip4 q) := by
  induction h with
  | rel _ _ hs =>
    refine Relation.EqvGen.rel _ _ ?_
    rcases hs with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
    · exact Or.inr (Or.inr ⟨u.swap, v.swap, by cases u <;> rfl, by cases v <;> rfl,
        by simpa [Sum.swap_swap] using huv⟩)
    · exact Or.inr (Or.inl ⟨u.swap, v.swap, by cases u <;> rfl, by cases v <;> rfl,
        by simpa [Sum.swap_swap] using huv⟩)
    · exact Or.inl ⟨u.swap, v.swap, by cases u <;> rfl, by cases v <;> rfl,
        by simpa [Sum.swap_swap] using huv⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem mul_assoc_partition {X : Type u} (α β γ : PartitionMonoid X) :
    (α * β) * γ = α * (β * γ) := by
  have hrhs : ∀ u w : X ⊕ X,
      (α * (β * γ)).Rel u w ↔ fourConn α β γ (outer4 u) (outer4 w) := fun u w ↦ by
    have hst : (α * (β * γ)).Rel u w ↔ ((star γ * star β) * star α).Rel u.swap w.swap := by
      rw [← star_mul_partition, ← star_mul_partition, rel_star_iff, Sum.swap_swap, Sum.swap_swap]
    rw [hst, mul_left_iff_fourConn]
    have hfl1 : outer4 u.swap = flip4 (outer4 u) := by cases u <;> rfl
    have hfl2 : outer4 w.swap = flip4 (outer4 w) := by cases w <;> rfl
    rw [hfl1, hfl2]
    refine ⟨fun h ↦ ?_, fourConn_flip4⟩
    have h' := fourConn_flip4 h
    have hf4 : ∀ p : Row4 X, flip4 (flip4 p) = p := fun p ↦ by cases p <;> rfl
    rwa [star_star, star_star, star_star, hf4, hf4] at h'
  exact ext_rel fun u w ↦ (mul_left_iff_fourConn α β γ u w).trans (hrhs u w).symm

instance instMonoidPartitionMonoid (X : Type u) : Monoid (PartitionMonoid X) where
  mul_assoc := mul_assoc_partition
  one_mul := one_mul_partition
  mul_one := mul_one_partition

instance instStarMulPartitionMonoid (X : Type u) : StarMul (PartitionMonoid X) where
  star_mul := star_mul_partition

end PartitionMonoid

/-! ### Partial Brauer Monoid $\mathcal{PB}_X$ (`main.tex:1343`) -/

/-- A partition $\alpha \in \mathcal{P}_X$ belongs to the *partial Brauer monoid* $\mathcal{PB}_X$
if every block of $\alpha$ has cardinality at most `2` (`main.tex:1343`). -/
def IsPartialBrauer {X : Type u} (α : PartitionMonoid X) : Prop :=
  ∀ B ∈ α.blocks, #B ≤ 2

/-- Equivalent three-point characterization of `IsPartialBrauer`: no block contains three pairwise
distinct vertices. -/
theorem isPartialBrauer_iff_atMostTwo {X : Type u} (α : PartitionMonoid X) :
    IsPartialBrauer α ↔
      ∀ u v w : X ⊕ X, α.Rel u v → α.Rel u w → u = v ∨ u = w ∨ v = w := by
  have hcard2 : #(ULift.{u} Bool) = (2 : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_bool, Cardinal.lift_ofNat]
  constructor
  · intro hPB u v w huv huw
    by_contra h3
    push Not at h3
    obtain ⟨huv_ne, huw_ne, hvw_ne⟩ := h3
    let B : Set (X ⊕ X) := { z : X ⊕ X | α.Rel u z }
    have hB_le : #B ≤ #(ULift.{u} Bool) := hcard2.symm ▸ hPB B ⟨u, rfl⟩
    obtain ⟨k⟩ := (Cardinal.le_def B (ULift.{u} Bool)).mp hB_le
    let ku : Bool := (k ⟨u, α.rel_refl u⟩).down
    let kv : Bool := (k ⟨v, huv⟩).down
    let kw : Bool := (k ⟨w, huw⟩).down
    have h12 : ku ≠ kv := fun h ↦ huv_ne <|
      congrArg Subtype.val (k.injective (ULift.ext h))
    have h13 : ku ≠ kw := fun h ↦ huw_ne <|
      congrArg Subtype.val (k.injective (ULift.ext h))
    have h23 : kv ≠ kw := fun h ↦ hvw_ne <|
      congrArg Subtype.val (k.injective (ULift.ext h))
    cases hbu : ku <;> cases hbv : kv <;> cases hbw : kw <;> simp_all
  · intro h3
    rintro B ⟨u, rfl⟩
    classical
    let g : ULift.{u} Bool → { z : X ⊕ X | α.Rel u z } := fun b ↦
      match b.down with
      | false => ⟨u, α.rel_refl u⟩
      | true =>
        if h : ∃ v : X ⊕ X, α.Rel u v ∧ v ≠ u then
          ⟨Classical.choose h, (Classical.choose_spec h).1⟩
        else
          ⟨u, α.rel_refl u⟩
    have hg_surj : Function.Surjective g := by
      rintro ⟨w, huw⟩
      by_cases hwu : w = u
      · subst hwu
        exact ⟨ULift.up false, rfl⟩
      · have hex : ∃ v : X ⊕ X, α.Rel u v ∧ v ≠ u := ⟨w, huw, hwu⟩
        obtain ⟨hv_rel, hv_ne⟩ := Classical.choose_spec hex
        have htri := h3 u (Classical.choose hex) w hv_rel huw
        have hvw : Classical.choose hex = w :=
          (htri.resolve_left hv_ne.symm).resolve_left (Ne.symm hwu)
        refine ⟨ULift.up true, Subtype.ext ?_⟩
        dsimp only [g]
        simp only [hex, ↓reduceDIte, hvw]
    rw [← hcard2]
    exact Cardinal.mk_le_of_surjective hg_surj

theorem isPartialBrauer_mul {X : Type u} {α β : PartitionMonoid X}
    (hα : IsPartialBrauer α) (hβ : IsPartialBrauer β) :
    IsPartialBrauer (α * β) := by
  rw [isPartialBrauer_iff_atMostTwo] at hα hβ ⊢
  intro u₀ v₁ v₂ hv₁ hv₂
  let stepA : PartitionMonoid.RowVertex X → PartitionMonoid.RowVertex X → Prop := fun p q ↦
    p ≠ q ∧ ∃ a b : X ⊕ X, PartitionMonoid.embedDown a = p ∧
      PartitionMonoid.embedDown b = q ∧ α.Rel a b
  let stepB : PartitionMonoid.RowVertex X → PartitionMonoid.RowVertex X → Prop := fun p q ↦
    p ≠ q ∧ ∃ a b : X ⊕ X, PartitionMonoid.embedUp a = p ∧
      PartitionMonoid.embedUp b = q ∧ β.Rel a b
  have hA_symm : ∀ {p q}, stepA p q → stepA q p := fun ⟨hne, a, b, ha, hb, hr⟩ ↦
    ⟨hne.symm, b, a, hb, ha, PartitionMonoid.rel_symm hr⟩
  have hB_symm : ∀ {p q}, stepB p q → stepB q p := fun ⟨hne, a, b, ha, hb, hr⟩ ↦
    ⟨hne.symm, b, a, hb, ha, PartitionMonoid.rel_symm hr⟩
  have hA_uniq : ∀ {p q₁ q₂}, stepA p q₁ → stepA p q₂ → q₁ = q₂ := by
    rintro p q₁ q₂ ⟨hne1, a₁, b₁, ha₁, rfl, hr₁⟩ ⟨hne2, a₂, b₂, ha₂, rfl, hr₂⟩
    obtain rfl : a₁ = a₂ := PartitionMonoid.embedDown_injective X (ha₁.trans ha₂.symm)
    rcases hα a₁ b₁ b₂ hr₁ hr₂ with rfl | rfl | rfl
    · exact absurd ha₁.symm hne1
    · exact absurd ha₂.symm hne2
    · rfl
  have hB_uniq : ∀ {p q₁ q₂}, stepB p q₁ → stepB p q₂ → q₁ = q₂ := by
    rintro p q₁ q₂ ⟨hne1, a₁, b₁, ha₁, rfl, hr₁⟩ ⟨hne2, a₂, b₂, ha₂, rfl, hr₂⟩
    obtain rfl : a₁ = a₂ := PartitionMonoid.embedUp_injective X (ha₁.trans ha₂.symm)
    rcases hβ a₁ b₁ b₂ hr₁ hr₂ with rfl | rfl | rfl
    · exact absurd ha₁.symm hne1
    · exact absurd ha₂.symm hne2
    · rfl
  have hno_botA : ∀ x q, ¬ stepA (.bot x) q := by
    rintro x _ ⟨_, a, _, ha, _, _⟩
    cases a <;> cases ha
  have hno_topB : ∀ x q, ¬ stepB (.top x) q := by
    rintro x _ ⟨_, a, _, ha, _, _⟩
    cases a <;> cases ha
  classical
  let nextOf : Bool → PartitionMonoid.RowVertex X → Option (PartitionMonoid.RowVertex X) :=
    fun b p ↦
      if b then
        if h : ∃ q, stepA p q then some (Classical.choose h) else none
      else
        if h : ∃ q, stepB p q then some (Classical.choose h) else none
  let b₀ : Bool := match u₀ with | .inl _ => true | .inr _ => false
  let o₀ : PartitionMonoid.RowVertex X := PartitionMonoid.embedOuter u₀
  let colAt : ℕ → Bool := fun n ↦ if n % 2 = 0 then b₀ else !b₀
  let ray : ℕ → Option (PartitionMonoid.RowVertex X) :=
    Nat.rec (some o₀) fun n prev ↦ prev.bind (nextOf (colAt n))
  have hnext_spec : ∀ {b p q}, nextOf b p = some q ↔ (if b then stepA p q else stepB p q) := by
    intro b p q
    cases b <;> dsimp only [nextOf]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        split_ifs at h with hex
        obtain rfl := Option.some.inj h
        exact Classical.choose_spec hex
      · intro hs
        have hex : ∃ q', stepB p q' := ⟨q, hs⟩
        simp only [hex, ↓reduceDIte, Option.some.injEq]
        exact hB_uniq (Classical.choose_spec hex) hs
    · simp only [↓reduceIte]
      constructor
      · intro h
        split_ifs at h with hex
        obtain rfl := Option.some.inj h
        exact Classical.choose_spec hex
      · intro hs
        have hex : ∃ q', stepA p q' := ⟨q, hs⟩
        simp only [hex, ↓reduceDIte, Option.some.injEq]
        exact hA_uniq (Classical.choose_spec hex) hs
  have hcol_succ : ∀ m : ℕ, colAt (m + 1) = !(colAt m) := fun m ↦ by
    dsimp only [colAt]
    by_cases hm : m % 2 = 0
    · have hm1 : ¬ (m + 1) % 2 = 0 := by omega
      simp [hm, hm1]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [hm, hm1]
  have hray_closed : ∀ {p q}, (∃ n, ray n = some p) →
      PartitionMonoid.prodGraphStep α β p q → (∃ n, ray n = some q) := by
    rintro p q ⟨n, hn⟩ hstep
    by_cases hpq : p = q
    · exact hpq ▸ ⟨n, hn⟩
    have hab : stepA p q ∨ stepB p q :=
      hstep.imp (fun ⟨a, b, ha, hb, hr⟩ ↦ ⟨hpq, a, b, ha, hb, hr⟩)
        fun ⟨a, b, ha, hb, hr⟩ ↦ ⟨hpq, a, b, ha, hb, hr⟩
    cases n with
    | zero =>
      have hp0 : p = o₀ := (Option.some.inj hn).symm
      subst hp0
      cases u₀ with
      | inl x =>
        rcases hab with hsA | hsB
        · refine ⟨1, ?_⟩
          change nextOf true (.top x) = some q
          exact hnext_spec.mpr hsA
        · exact (hno_topB x q hsB).elim
      | inr x =>
        rcases hab with hsA | hsB
        · exact (hno_botA x q hsA).elim
        · refine ⟨1, ?_⟩
          change nextOf false (.bot x) = some q
          exact hnext_spec.mpr hsB
    | succ m =>
      obtain ⟨prev, hprev, hnp⟩ := Option.bind_eq_some_iff.mp (hn : (ray m).bind _ = some p)
      rcases hab with hsA | hsB
      · cases hcm : colAt m
        · refine ⟨m + 2, ?_⟩
          change (ray (m + 1)).bind (nextOf (colAt (m + 1))) = some q
          rw [hn, hcol_succ m, hcm]; exact hnext_spec.mpr hsA
        · have hprevA : stepA prev p := by simpa [hcm] using hnext_spec.mp hnp
          exact (hA_uniq hsA (hA_symm hprevA)) ▸ ⟨m, hprev⟩
      · cases hcm : colAt m
        · have hprevB : stepB prev p := by simpa [hcm] using hnext_spec.mp hnp
          exact (hB_uniq hsB (hB_symm hprevB)) ▸ ⟨m, hprev⟩
        · refine ⟨m + 2, ?_⟩
          change (ray (m + 1)).bind (nextOf (colAt (m + 1))) = some q
          rw [hn, hcol_succ m, hcm]; exact hnext_spec.mpr hsB
  have hsym_step : ∀ {x y}, PartitionMonoid.prodGraphStep α β x y →
      PartitionMonoid.prodGraphStep α β y x := by
    rintro _ _ (⟨a, b, rfl, rfl, hr⟩ | ⟨a, b, rfl, rfl, hr⟩)
    · exact Or.inl ⟨b, a, rfl, rfl, PartitionMonoid.rel_symm hr⟩
    · exact Or.inr ⟨b, a, rfl, rfl, PartitionMonoid.rel_symm hr⟩
  have hrt_ray : ∀ {p q}, Relation.ReflTransGen (PartitionMonoid.prodGraphStep α β) p q →
      (∃ n, ray n = some p) → (∃ n, ray n = some q) := by
    intro p q hrt
    induction hrt with
    | refl => exact id
    | tail _ hs iht => exact fun hp ↦ hray_closed (iht hp) hs
  have hconn_ray : ∀ {p q}, PartitionMonoid.prodConn α β p q →
      (∃ n, ray n = some p) → (∃ n, ray n = some q) :=
    fun hc ↦ hrt_ray (PartitionMonoid.eqvGen_to_reflTransGen_of_symm hsym_step hc)
  have hstop_outer : ∀ (m : ℕ) (w : X ⊕ X),
      ray (m + 1) = some (PartitionMonoid.embedOuter w) → ray (m + 2) = none := by
    intro m w hm1
    obtain ⟨prev, hprev, hnp⟩ := Option.bind_eq_some_iff.mp hm1
    change (ray (m + 1)).bind (nextOf (colAt (m + 1))) = none
    rw [hm1, hcol_succ m]
    cases hcm : colAt m
    · have hsB : stepB prev (PartitionMonoid.embedOuter w) := by
        have := hnext_spec.mp hnp
        simpa [hcm] using this
      cases w with
      | inl x =>
        rcases hsB with ⟨_, a, b, _, hb, _⟩
        cases b <;> cases hb
      | inr x =>
        change nextOf true (.bot x) = none
        dsimp only [nextOf]
        simp only [↓reduceIte, dite_eq_right_iff]
        rintro ⟨q, hq⟩
        exact (hno_botA x q hq).elim
    · have hsA : stepA prev (PartitionMonoid.embedOuter w) := by
        have := hnext_spec.mp hnp
        simpa [hcm] using this
      cases w with
      | inl x =>
        change nextOf false (.top x) = none
        dsimp only [nextOf]
        simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_right_iff]
        rintro ⟨q, hq⟩
        exact (hno_topB x q hq).elim
      | inr x =>
        rcases hsA with ⟨_, a, b, _, hb, _⟩
        cases b <;> cases hb
  have hnone_tail : ∀ (k d : ℕ), ray k = none → ray (k + d) = none := by
    intro k d hk
    induction d with
    | zero => exact hk
    | succ d ih =>
      change (ray (k + d)).bind _ = none
      rw [ih]
      rfl
  obtain ⟨n₁, hn₁⟩ := hconn_ray hv₁ ⟨0, rfl⟩
  obtain ⟨n₂, hn₂⟩ := hconn_ray hv₂ ⟨0, rfl⟩
  cases n₁ with
  | zero =>
    have heq : o₀ = PartitionMonoid.embedOuter v₁ := Option.some.inj hn₁
    exact Or.inl (PartitionMonoid.embedOuter_injective X heq)
  | succ m₁ =>
    cases n₂ with
    | zero =>
      have heq : o₀ = PartitionMonoid.embedOuter v₂ := Option.some.inj hn₂
      exact Or.inr (Or.inl (PartitionMonoid.embedOuter_injective X heq))
    | succ m₂ =>
      have hm_eq : m₁ = m₂ := by
        rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
        · have hnone := hnone_tail (m₁ + 2) (m₂ - (m₁ + 1)) (hstop_outer m₁ v₁ hn₁)
          rw [show m₁ + 2 + (m₂ - (m₁ + 1)) = m₂ + 1 by omega] at hnone
          rw [hnone] at hn₂
          cases hn₂
        · rfl
        · have hnone := hnone_tail (m₂ + 2) (m₁ - (m₂ + 1)) (hstop_outer m₂ v₂ hn₂)
          rw [show m₂ + 2 + (m₁ - (m₂ + 1)) = m₁ + 1 by omega] at hnone
          rw [hnone] at hn₁
          cases hn₁
      subst hm_eq
      rw [hn₁] at hn₂
      exact Or.inr (Or.inr (PartitionMonoid.embedOuter_injective X (Option.some.inj hn₂)))

/-- The partial Brauer monoid $\mathcal{PB}_X$ as a submonoid of $\mathcal{P}_X$
(`main.tex:1343`). -/
def partialBrauerSubmonoid (X : Type u) : Submonoid (PartitionMonoid X) where
  carrier := { α : PartitionMonoid X | IsPartialBrauer α }
  one_mem' := (isPartialBrauer_iff_atMostTwo 1).mpr fun u v w huv huw ↦ by
    cases u <;> cases v <;> cases w <;>
      (simp only [PartitionMonoid.rel_one_iff, Sum.elim_inl, Sum.elim_inr, id_eq] at huv huw;
       subst huv huw; simp)
  mul_mem' := isPartialBrauer_mul

theorem star_mem_partialBrauerSubmonoid {X : Type u} {α : PartitionMonoid X}
    (hα : α ∈ partialBrauerSubmonoid X) : star α ∈ partialBrauerSubmonoid X := by
  change IsPartialBrauer (star α)
  change IsPartialBrauer α at hα
  rw [isPartialBrauer_iff_atMostTwo] at hα ⊢
  intro u v w huv huw
  have hsw : ∀ {x y : X ⊕ X}, x.swap = y.swap → x = y :=
    fun h ↦ by simpa only [Sum.swap_swap] using congrArg Sum.swap h
  rcases hα u.swap v.swap w.swap huv huw with h | h | h
  · exact Or.inl (hsw h)
  · exact Or.inr (Or.inl (hsw h))
  · exact Or.inr (Or.inr (hsw h))

/-! ### Theorem `\label{thm:P_X}` (`main.tex:1413-1442`) -/

/-- Five-fold bijection `Fin 5 × X ≃ X` partitioning `X` into 5 blocks (`main.tex:1430`). -/
noncomputable def split5 (X : Type u) [Infinite X] : Fin 5 × X ≃ X :=
  Classical.choice <| Cardinal.eq.mp <| by
    rw [Cardinal.mk_prod, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero]
    exact Cardinal.mul_eq_right (Cardinal.aleph0_le_mk X)
      ((Cardinal.natCast_lt_aleph0 (n := 5)).le.trans (Cardinal.aleph0_le_mk X))
      (Nat.cast_ne_zero.mpr (by decide))

/-- Block classifier defining the partial Brauer generator $\alpha$ (`main.tex:1431`). -/
noncomputable def alphaTag {X : Type u} [Infinite X] : X ⊕ X → (X ⊕ X) ⊕ X
  | .inl x => .inl (.inl x)
  | .inr y =>
    let p := (split5 X).symm y
    match p.1 with
    | ⟨0, _⟩ => .inl (.inl p.2)
    | ⟨1, _⟩ => .inl (.inr p.2)
    | ⟨2, _⟩ => .inl (.inr p.2)
    | ⟨3, _⟩ => .inr y
    | ⟨4, _⟩ => .inr y

/-- Block classifier defining the partial Brauer generator $\beta$ (`main.tex:1432`). -/
noncomputable def betaTag {X : Type u} [Infinite X] : X ⊕ X → (X ⊕ X) ⊕ X
  | .inl x => .inl (.inl x)
  | .inr y =>
    let p := (split5 X).symm y
    match p.1 with
    | ⟨4, _⟩ => .inl (.inl p.2)
    | ⟨2, _⟩ => .inl (.inr p.2)
    | ⟨3, _⟩ => .inl (.inr p.2)
    | ⟨0, _⟩ => .inr y
    | ⟨1, _⟩ => .inr y

/-- Generator $\alpha \in \mathcal{PB}_X$ (`main.tex:1431`, Figure 2 left). -/
noncomputable def pbAlpha (X : Type u) [Infinite X] : PartitionMonoid X :=
  ⟨Setoid.ker alphaTag⟩

/-- Generator $\beta \in \mathcal{PB}_X$ (`main.tex:1432`, Figure 2 right). -/
noncomputable def pbBeta (X : Type u) [Infinite X] : PartitionMonoid X :=
  ⟨Setoid.ker betaTag⟩

theorem pbAlpha_mem_partialBrauerSubmonoid (X : Type u) [Infinite X] :
    pbAlpha X ∈ partialBrauerSubmonoid X := by
  change IsPartialBrauer (pbAlpha X)
  rw [isPartialBrauer_iff_atMostTwo]
  let decTag : X ⊕ X → Bool × ((X ⊕ X) ⊕ X) := fun u ↦
    match u with
    | .inl _ => (false, alphaTag u)
    | .inr y =>
      let i := ((split5 X).symm y).1
      (decide (i = 0 ∨ i = 2), alphaTag u)
  have hdec_inj : Function.Injective decTag := by
    rintro (x₁ | y₁) (x₂ | y₂) h
    · obtain ⟨_, htag⟩ := Prod.mk.inj h
      cases htag
      rfl
    · obtain ⟨hb, htag⟩ := Prod.mk.inj h
      dsimp only [decTag, alphaTag] at hb htag
      rcases h2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
      rw [h2] at hb htag
      fin_cases i₂ <;> simp at hb htag
    · obtain ⟨hb, htag⟩ := Prod.mk.inj h
      dsimp only [decTag, alphaTag] at hb htag
      rcases h1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
      rw [h1] at hb htag
      fin_cases i₁ <;> simp at hb htag
    · obtain ⟨hb, htag⟩ := Prod.mk.inj h
      dsimp only [decTag, alphaTag] at hb htag
      rcases h1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
      rcases h2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
      rw [h1, h2] at hb htag
      fin_cases i₁ <;> fin_cases i₂ <;> cases htag
      all_goals first
        | rfl
        | (simp at hb; done)
        | exact congrArg Sum.inr ((split5 X).symm.injective (h1.trans h2.symm))
  intro u v w huv huw
  have hdec2 : ∀ z, (decTag z).2 = alphaTag z := fun z ↦ by cases z <;> rfl
  have htv : (decTag u).2 = (decTag v).2 := (hdec2 u).trans (huv.trans (hdec2 v).symm)
  have htw : (decTag u).2 = (decTag w).2 := (hdec2 u).trans (huw.trans (hdec2 w).symm)
  by_cases h12 : (decTag u).1 = (decTag v).1
  · exact Or.inl (hdec_inj (Prod.ext h12 htv))
  · by_cases h13 : (decTag u).1 = (decTag w).1
    · exact Or.inr (Or.inl (hdec_inj (Prod.ext h13 htw)))
    · have h23 : (decTag v).1 = (decTag w).1 := by
        cases hbu : (decTag u).1 <;> cases hbv : (decTag v).1 <;> cases hbw : (decTag w).1 <;>
          simp_all
      exact Or.inr (Or.inr (hdec_inj (Prod.ext h23 (htv.symm.trans htw))))

theorem pbBeta_mem_partialBrauerSubmonoid (X : Type u) [Infinite X] :
    pbBeta X ∈ partialBrauerSubmonoid X := by
  change IsPartialBrauer (pbBeta X)
  rw [isPartialBrauer_iff_atMostTwo]
  let decTag : X ⊕ X → Bool × ((X ⊕ X) ⊕ X) := fun u ↦
    match u with
    | .inl _ => (false, betaTag u)
    | .inr y =>
      let i := ((split5 X).symm y).1
      (decide (i = 4 ∨ i = 3), betaTag u)
  have hdec_inj : Function.Injective decTag := by
    rintro (x₁ | y₁) (x₂ | y₂) h
    · obtain ⟨_, htag⟩ := Prod.mk.inj h
      cases htag
      rfl
    · obtain ⟨hb, htag⟩ := Prod.mk.inj h
      dsimp only [decTag, betaTag] at hb htag
      rcases h2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
      rw [h2] at hb htag
      fin_cases i₂ <;> simp at hb htag
    · obtain ⟨hb, htag⟩ := Prod.mk.inj h
      dsimp only [decTag, betaTag] at hb htag
      rcases h1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
      rw [h1] at hb htag
      fin_cases i₁ <;> simp at hb htag
    · obtain ⟨hb, htag⟩ := Prod.mk.inj h
      dsimp only [decTag, betaTag] at hb htag
      rcases h1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
      rcases h2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
      rw [h1, h2] at hb htag
      fin_cases i₁ <;> fin_cases i₂ <;> cases htag
      all_goals first
        | rfl
        | (simp at hb; done)
        | exact congrArg Sum.inr ((split5 X).symm.injective (h1.trans h2.symm))
  intro u v w huv huw
  have hdec2 : ∀ z, (decTag z).2 = betaTag z := fun z ↦ by cases z <;> rfl
  have htv : (decTag u).2 = (decTag v).2 := (hdec2 u).trans (huv.trans (hdec2 v).symm)
  have htw : (decTag u).2 = (decTag w).2 := (hdec2 u).trans (huw.trans (hdec2 w).symm)
  by_cases h12 : (decTag u).1 = (decTag v).1
  · exact Or.inl (hdec_inj (Prod.ext h12 htv))
  · by_cases h13 : (decTag u).1 = (decTag w).1
    · exact Or.inr (Or.inl (hdec_inj (Prod.ext h13 htw)))
    · have h23 : (decTag v).1 = (decTag w).1 := by
        cases hbu : (decTag u).1 <;> cases hbv : (decTag v).1 <;> cases hbw : (decTag w).1 <;>
          simp_all
      exact Or.inr (Or.inr (hdec_inj (Prod.ext h23 (htv.symm.trans htw))))

/-- Vertex encoding for the gluing partition $\gamma(\theta, \varphi)$ (`main.tex:1436`). -/
noncomputable def gammaCode {X : Type u} [Infinite X] : X ⊕ X → (X ⊕ X) ⊕ X ⊕ (X ⊕ X)
  | .inr x => .inr (.inl x)
  | .inl y =>
    let p := (split5 X).symm y
    match p.1 with
    | ⟨0, _⟩ => .inl (.inl p.2)
    | ⟨1, _⟩ => .inl (.inr p.2)
    | ⟨2, _⟩ => .inr (.inl p.2)
    | ⟨3, _⟩ => .inr (.inr (.inr p.2))
    | ⟨4, _⟩ => .inr (.inr (.inl p.2))

/-- Target equivalence relation on `gammaCode` codes inducing $\gamma(\theta, \varphi)$. -/
def gammaTargetRel {X : Type u} (θ φ : PartitionMonoid X) :
    (X ⊕ X) ⊕ X ⊕ (X ⊕ X) → (X ⊕ X) ⊕ X ⊕ (X ⊕ X) → Prop
  | .inl u, .inl v => θ.Rel u v
  | .inr (.inl x), .inr (.inl y) => x = y
  | .inr (.inr u), .inr (.inr v) => φ.Rel u v
  | _, _ => False

theorem gammaTargetRel_symm {X : Type u} {θ φ : PartitionMonoid X}
    {c₁ c₂ : (X ⊕ X) ⊕ X ⊕ (X ⊕ X)} (h : gammaTargetRel θ φ c₁ c₂) :
    gammaTargetRel θ φ c₂ c₁ := by
  rcases c₁ with a₁ | (x₁ | b₁) <;> rcases c₂ with a₂ | (x₂ | b₂) <;>
    try exact h.elim
  · exact PartitionMonoid.rel_symm h
  · exact h.symm
  · exact PartitionMonoid.rel_symm h

theorem gammaTargetRel_trans {X : Type u} {θ φ : PartitionMonoid X}
    {c₁ c₂ c₃ : (X ⊕ X) ⊕ X ⊕ (X ⊕ X)}
    (h1 : gammaTargetRel θ φ c₁ c₂) (h2 : gammaTargetRel θ φ c₂ c₃) :
    gammaTargetRel θ φ c₁ c₃ := by
  rcases c₁ with a₁ | (x₁ | b₁) <;> rcases c₂ with a₂ | (x₂ | b₂) <;>
    rcases c₃ with a₃ | (x₃ | b₃) <;>
    (try exact h1.elim) <;> (try exact h2.elim)
  · exact PartitionMonoid.rel_trans h1 h2
  · exact h1.trans h2
  · exact PartitionMonoid.rel_trans h1 h2

/-- Pairing partition $\gamma(\theta, \varphi) \in \mathcal{P}_X$ (`main.tex:1440`, Figure 3). -/
noncomputable def pGamma {X : Type u} [Infinite X] (θ φ : PartitionMonoid X) :
    PartitionMonoid X where
  toSetoid :=
    { r := fun u v ↦ gammaTargetRel θ φ (gammaCode u) (gammaCode v)
      iseqv :=
        { refl := fun u ↦ by
            rcases gammaCode u with a | (x | b)
            · exact θ.rel_refl a
            · rfl
            · exact φ.rel_refl b
          symm := gammaTargetRel_symm
          trans := gammaTargetRel_trans } }

theorem pGamma_mem_partialBrauerSubmonoid {X : Type u} [Infinite X]
    {θ φ : PartitionMonoid X} (hθ : θ ∈ partialBrauerSubmonoid X)
    (hφ : φ ∈ partialBrauerSubmonoid X) :
    pGamma θ φ ∈ partialBrauerSubmonoid X := by
  change IsPartialBrauer (pGamma θ φ)
  rw [isPartialBrauer_iff_atMostTwo]
  have hθ3 := (isPartialBrauer_iff_atMostTwo θ).mp hθ
  have hφ3 := (isPartialBrauer_iff_atMostTwo φ).mp hφ
  have hcodeL_inj : ∀ {u v : X ⊕ X} {a : X ⊕ X},
      gammaCode u = .inl a → gammaCode v = .inl a → u = v := by
    rintro (y₁ | x₁) (y₂ | x₂) a h1 h2 <;> dsimp only [gammaCode] at h1 h2
    · rcases hp1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
      rcases hp2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
      rw [hp1] at h1
      rw [hp2] at h2
      have hpair : (split5 X).symm y₁ = (split5 X).symm y₂ := by
        rw [hp1, hp2]
        fin_cases i₁ <;> fin_cases i₂ <;> cases h1 <;> cases h2 <;> rfl
      exact congrArg Sum.inl ((split5 X).symm.injective hpair)
    · cases h2
    · cases h1
    · cases h1
  have hcodeR_inj : ∀ {u v : X ⊕ X} {b : X ⊕ X},
      gammaCode u = .inr (.inr b) → gammaCode v = .inr (.inr b) → u = v := by
    rintro (y₁ | x₁) (y₂ | x₂) b h1 h2 <;> dsimp only [gammaCode] at h1 h2
    · rcases hp1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
      rcases hp2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
      rw [hp1] at h1
      rw [hp2] at h2
      have hpair : (split5 X).symm y₁ = (split5 X).symm y₂ := by
        rw [hp1, hp2]
        fin_cases i₁ <;> fin_cases i₂ <;> cases h1 <;> cases h2 <;> rfl
      exact congrArg Sum.inl ((split5 X).symm.injective hpair)
    · cases h2
    · cases h1
    · cases h1
  have hcodeM_eq : ∀ {u : X ⊕ X} {x : X},
      gammaCode u = .inr (.inl x) → u = .inr x ∨ u = .inl (split5 X (2, x)) := by
    rintro (y | z) x h
    · dsimp only [gammaCode] at h
      rcases hp : (split5 X).symm y with ⟨i, w⟩
      rw [hp] at h
      fin_cases i <;> cases h
      right
      have hy : split5 X ((split5 X).symm y) = y := (split5 X).apply_symm_apply y
      rw [hp] at hy
      exact congrArg Sum.inl hy.symm
    · cases h
      exact Or.inl rfl
  intro u v w huv huw
  change gammaTargetRel θ φ (gammaCode u) (gammaCode v) at huv
  change gammaTargetRel θ φ (gammaCode u) (gammaCode w) at huw
  rcases hcu : gammaCode u with a₁ | (x₁ | b₁)
  · rcases hcv : gammaCode v with a₂ | _
    · rcases hcw : gammaCode w with a₃ | _
      · rw [hcu, hcv] at huv; rw [hcu, hcw] at huw
        rcases hθ3 a₁ a₂ a₃ huv huw with rfl | rfl | rfl
        · exact Or.inl (hcodeL_inj hcu hcv)
        · exact Or.inr (Or.inl (hcodeL_inj hcu hcw))
        · exact Or.inr (Or.inr (hcodeL_inj hcv hcw))
      · rw [hcu, hcw] at huw; exact False.elim huw
    · rw [hcu, hcv] at huv; exact False.elim huv
  · rcases hcv : gammaCode v with _ | (x₂ | _)
    · rw [hcu, hcv] at huv; exact False.elim huv
    · rcases hcw : gammaCode w with _ | (x₃ | _)
      · rw [hcu, hcw] at huw; exact False.elim huw
      · rw [hcu, hcv] at huv; rw [hcu, hcw] at huw
        change x₁ = x₂ at huv; change x₁ = x₃ at huw
        subst huv huw
        rcases hcodeM_eq hcu with rfl | rfl <;>
          rcases hcodeM_eq hcv with rfl | rfl <;>
          rcases hcodeM_eq hcw with rfl | rfl <;> simp
      · rw [hcu, hcw] at huw; exact False.elim huw
    · rw [hcu, hcv] at huv; exact False.elim huv
  · rcases hcv : gammaCode v with _ | (_ | b₂)
    · rw [hcu, hcv] at huv; exact False.elim huv
    · rw [hcu, hcv] at huv; exact False.elim huv
    · rcases hcw : gammaCode w with _ | (_ | b₃)
      · rw [hcu, hcw] at huw; exact False.elim huw
      · rw [hcu, hcw] at huw; exact False.elim huw
      · rw [hcu, hcv] at huv; rw [hcu, hcw] at huw
        rcases hφ3 b₁ b₂ b₃ huv huw with rfl | rfl | rfl
        · exact Or.inl (hcodeR_inj hcu hcv)
        · exact Or.inr (Or.inl (hcodeR_inj hcu hcw))
        · exact Or.inr (Or.inr (hcodeR_inj hcv hcw))

@[simp] theorem pbAlpha_mul_pGamma {X : Type u} [Infinite X] (θ φ : PartitionMonoid X) :
    pbAlpha X * pGamma θ φ = θ := by
  let collapseA : PartitionMonoid.RowVertex X → (X ⊕ X) ⊕ (X ⊕ X)
    | .top x => .inl (.inl x)
    | .bot x => .inl (.inr x)
    | .mid y =>
      let p := (split5 X).symm y
      match p.1 with
      | ⟨0, _⟩ => .inl (.inl p.2)
      | ⟨1, _⟩ => .inl (.inr p.2)
      | ⟨2, _⟩ => .inl (.inr p.2)
      | ⟨3, _⟩ => .inr (.inr p.2)
      | ⟨4, _⟩ => .inr (.inl p.2)
  let invRel : (X ⊕ X) ⊕ (X ⊕ X) → (X ⊕ X) ⊕ (X ⊕ X) → Prop
    | .inl u, .inl v => θ.Rel u v
    | .inr u, .inr v => φ.Rel u v
    | _, _ => False
  have hstep : ∀ {p q : PartitionMonoid.RowVertex X},
      PartitionMonoid.prodGraphStep (pbAlpha X) (pGamma θ φ) p q →
        invRel (collapseA p) (collapseA q) := by
    rintro _ _ (⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩)
    · change alphaTag u = alphaTag v at huv
      rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
      · cases huv; exact θ.rel_refl _
      · dsimp only [alphaTag] at huv
        rcases hp2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
        rw [hp2] at huv
        dsimp only [PartitionMonoid.embedDown, collapseA]
        rw [hp2]
        fin_cases i₂ <;> cases huv
        exact θ.rel_refl _
      · dsimp only [alphaTag] at huv
        rcases hp1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
        rw [hp1] at huv
        dsimp only [PartitionMonoid.embedDown, collapseA]
        rw [hp1]
        fin_cases i₁ <;> cases huv
        exact θ.rel_refl _
      · dsimp only [alphaTag] at huv
        rcases hp1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
        rcases hp2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
        rw [hp1, hp2] at huv
        dsimp only [PartitionMonoid.embedDown, collapseA]
        rw [hp1, hp2]
        fin_cases i₁ <;> fin_cases i₂ <;> cases huv
        all_goals first
          | exact θ.rel_refl _
          | (have h12 := (Prod.mk.inj (hp1.symm.trans hp2)).1; simp at h12; done)
          | (obtain ⟨_, rfl⟩ := Prod.mk.inj (hp1.symm.trans hp2); exact φ.rel_refl _)
    · change gammaTargetRel θ φ (gammaCode u) (gammaCode v) at huv
      rcases u with y₁ | x₁ <;> rcases v with y₂ | x₂
      · dsimp only [gammaCode] at huv
        rcases hp1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
        rcases hp2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
        rw [hp1, hp2] at huv
        dsimp only [PartitionMonoid.embedUp, collapseA]
        rw [hp1, hp2]
        fin_cases i₁ <;> fin_cases i₂ <;> try cases huv
        all_goals first | exact huv | exact θ.rel_refl _
      · dsimp only [gammaCode] at huv
        rcases hp1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
        rw [hp1] at huv
        dsimp only [PartitionMonoid.embedUp, collapseA]
        rw [hp1]
        fin_cases i₁ <;> cases huv
        exact θ.rel_refl _
      · dsimp only [gammaCode] at huv
        rcases hp2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
        rw [hp2] at huv
        dsimp only [PartitionMonoid.embedUp, collapseA]
        rw [hp2]
        fin_cases i₂ <;> cases huv
        exact θ.rel_refl _
      · cases huv
        exact θ.rel_refl _
  refine PartitionMonoid.ext_rel fun u v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hwalk : ∀ {p q : PartitionMonoid.RowVertex X},
        PartitionMonoid.prodConn (pbAlpha X) (pGamma θ φ) p q →
          invRel (collapseA p) (collapseA q) := by
      intro p q hc
      induction hc with
      | rel _ _ hs => exact hstep hs
      | refl a =>
        rcases collapseA a with x | x
        · exact θ.rel_refl x
        · exact φ.rel_refl x
      | symm a b _ ih =>
        rcases ha : collapseA a with x | x <;> rcases hb : collapseA b with y | y <;>
          rw [ha, hb] at ih
        · exact PartitionMonoid.rel_symm ih
        · exact ih.elim
        · exact ih.elim
        · exact PartitionMonoid.rel_symm ih
      | trans a b c _ _ ih1 ih2 =>
        rcases ha : collapseA a with x | x <;> rcases hb : collapseA b with y | y <;>
          rcases hc' : collapseA c with z | z <;>
          rw [ha, hb] at ih1 <;> rw [hb, hc'] at ih2
        all_goals try exact ih1.elim
        all_goals try exact ih2.elim
        all_goals exact PartitionMonoid.rel_trans ih1 ih2
    have hres := hwalk h
    cases u <;> cases v <;> exact hres
  · let midAB : X ⊕ X → X
      | .inl x => split5 X (0, x)
      | .inr x => split5 X (1, x)
    have hlink : ∀ w : X ⊕ X,
        PartitionMonoid.prodConn (pbAlpha X) (pGamma θ φ)
          (PartitionMonoid.embedOuter w) (.mid (midAB w)) := by
      rintro (x | x)
      · refine Relation.EqvGen.rel _ _ (Or.inl ⟨.inl x, .inr (split5 X (0, x)), rfl, rfl, ?_⟩)
        change alphaTag (.inl x) = alphaTag (.inr (split5 X (0, x)))
        simp [alphaTag]
      · have hs1 : PartitionMonoid.prodGraphStep (pbAlpha X) (pGamma θ φ)
            (.bot x) (.mid (split5 X (2, x))) := by
          refine Or.inr ⟨.inr x, .inl (split5 X (2, x)), rfl, rfl, ?_⟩
          change gammaTargetRel θ φ (gammaCode (.inr x)) (gammaCode (.inl (split5 X (2, x))))
          simp [gammaCode, gammaTargetRel]
        have hs2 : PartitionMonoid.prodGraphStep (pbAlpha X) (pGamma θ φ)
            (.mid (split5 X (2, x))) (.mid (split5 X (1, x))) := by
          refine Or.inl ⟨.inr (split5 X (2, x)), .inr (split5 X (1, x)), rfl, rfl, ?_⟩
          change alphaTag (.inr (split5 X (2, x))) = alphaTag (.inr (split5 X (1, x)))
          simp [alphaTag]
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ hs1) (Relation.EqvGen.rel _ _ hs2)
    have hmid : PartitionMonoid.prodGraphStep (pbAlpha X) (pGamma θ φ)
        (.mid (midAB u)) (.mid (midAB v)) := by
      refine Or.inr ⟨.inl (midAB u), .inl (midAB v), rfl, rfl, ?_⟩
      change gammaTargetRel θ φ (gammaCode (.inl (midAB u))) (gammaCode (.inl (midAB v)))
      cases u <;> cases v <;> simpa [midAB, gammaCode, gammaTargetRel] using h
    exact Relation.EqvGen.trans _ _ _ (hlink u)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hmid)
        (Relation.EqvGen.symm _ _ (hlink v)))

@[simp] theorem pbBeta_mul_pGamma {X : Type u} [Infinite X] (θ φ : PartitionMonoid X) :
    pbBeta X * pGamma θ φ = φ := by
  let collapseB : PartitionMonoid.RowVertex X → (X ⊕ X) ⊕ (X ⊕ X)
    | .top x => .inr (.inl x)
    | .bot x => .inr (.inr x)
    | .mid y =>
      let p := (split5 X).symm y
      match p.1 with
      | ⟨0, _⟩ => .inl (.inl p.2)
      | ⟨1, _⟩ => .inl (.inr p.2)
      | ⟨2, _⟩ => .inr (.inr p.2)
      | ⟨3, _⟩ => .inr (.inr p.2)
      | ⟨4, _⟩ => .inr (.inl p.2)
  let invRel : (X ⊕ X) ⊕ (X ⊕ X) → (X ⊕ X) ⊕ (X ⊕ X) → Prop
    | .inl u, .inl v => θ.Rel u v
    | .inr u, .inr v => φ.Rel u v
    | _, _ => False
  have hstep : ∀ {p q : PartitionMonoid.RowVertex X},
      PartitionMonoid.prodGraphStep (pbBeta X) (pGamma θ φ) p q →
        invRel (collapseB p) (collapseB q) := by
    rintro _ _ (⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩)
    · change betaTag u = betaTag v at huv
      rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
      · cases huv; exact φ.rel_refl _
      · dsimp only [betaTag] at huv
        rcases hp2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
        rw [hp2] at huv
        dsimp only [PartitionMonoid.embedDown, collapseB]
        rw [hp2]
        fin_cases i₂ <;> cases huv
        exact φ.rel_refl _
      · dsimp only [betaTag] at huv
        rcases hp1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
        rw [hp1] at huv
        dsimp only [PartitionMonoid.embedDown, collapseB]
        rw [hp1]
        fin_cases i₁ <;> cases huv
        exact φ.rel_refl _
      · dsimp only [betaTag] at huv
        rcases hp1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
        rcases hp2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
        rw [hp1, hp2] at huv
        dsimp only [PartitionMonoid.embedDown, collapseB]
        rw [hp1, hp2]
        fin_cases i₁ <;> fin_cases i₂ <;> cases huv
        all_goals first
          | exact φ.rel_refl _
          | (have h12 := (Prod.mk.inj (hp1.symm.trans hp2)).1; simp at h12; done)
          | (obtain ⟨_, rfl⟩ := Prod.mk.inj (hp1.symm.trans hp2); exact θ.rel_refl _)
    · change gammaTargetRel θ φ (gammaCode u) (gammaCode v) at huv
      rcases u with y₁ | x₁ <;> rcases v with y₂ | x₂
      · dsimp only [gammaCode] at huv
        rcases hp1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
        rcases hp2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
        rw [hp1, hp2] at huv
        dsimp only [PartitionMonoid.embedUp, collapseB]
        rw [hp1, hp2]
        fin_cases i₁ <;> fin_cases i₂ <;> try cases huv
        all_goals first | exact huv | exact φ.rel_refl _
      · dsimp only [gammaCode] at huv
        rcases hp1 : (split5 X).symm y₁ with ⟨i₁, z₁⟩
        rw [hp1] at huv
        dsimp only [PartitionMonoid.embedUp, collapseB]
        rw [hp1]
        fin_cases i₁ <;> cases huv
        exact φ.rel_refl _
      · dsimp only [gammaCode] at huv
        rcases hp2 : (split5 X).symm y₂ with ⟨i₂, z₂⟩
        rw [hp2] at huv
        dsimp only [PartitionMonoid.embedUp, collapseB]
        rw [hp2]
        fin_cases i₂ <;> cases huv
        exact φ.rel_refl _
      · cases huv
        exact φ.rel_refl _
  refine PartitionMonoid.ext_rel fun u v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hwalk : ∀ {p q : PartitionMonoid.RowVertex X},
        PartitionMonoid.prodConn (pbBeta X) (pGamma θ φ) p q →
          invRel (collapseB p) (collapseB q) := by
      intro p q hc
      induction hc with
      | rel _ _ hs => exact hstep hs
      | refl a =>
        rcases collapseB a with x | x
        · exact θ.rel_refl x
        · exact φ.rel_refl x
      | symm a b _ ih =>
        rcases ha : collapseB a with x | x <;> rcases hb : collapseB b with y | y <;>
          rw [ha, hb] at ih
        · exact PartitionMonoid.rel_symm ih
        · exact ih.elim
        · exact ih.elim
        · exact PartitionMonoid.rel_symm ih
      | trans a b c _ _ ih1 ih2 =>
        rcases ha : collapseB a with x | x <;> rcases hb : collapseB b with y | y <;>
          rcases hc' : collapseB c with z | z <;>
          rw [ha, hb] at ih1 <;> rw [hb, hc'] at ih2
        all_goals try exact ih1.elim
        all_goals try exact ih2.elim
        all_goals exact PartitionMonoid.rel_trans ih1 ih2
    have hres := hwalk h
    cases u <;> cases v <;> exact hres
  · let midED : X ⊕ X → X
      | .inl x => split5 X (4, x)
      | .inr x => split5 X (3, x)
    have hlink : ∀ w : X ⊕ X,
        PartitionMonoid.prodConn (pbBeta X) (pGamma θ φ)
          (PartitionMonoid.embedOuter w) (.mid (midED w)) := by
      rintro (x | x)
      · refine Relation.EqvGen.rel _ _ (Or.inl ⟨.inl x, .inr (split5 X (4, x)), rfl, rfl, ?_⟩)
        change betaTag (.inl x) = betaTag (.inr (split5 X (4, x)))
        simp [betaTag]
      · have hs1 : PartitionMonoid.prodGraphStep (pbBeta X) (pGamma θ φ)
            (.bot x) (.mid (split5 X (2, x))) := by
          refine Or.inr ⟨.inr x, .inl (split5 X (2, x)), rfl, rfl, ?_⟩
          change gammaTargetRel θ φ (gammaCode (.inr x)) (gammaCode (.inl (split5 X (2, x))))
          simp [gammaCode, gammaTargetRel]
        have hs2 : PartitionMonoid.prodGraphStep (pbBeta X) (pGamma θ φ)
            (.mid (split5 X (2, x))) (.mid (split5 X (3, x))) := by
          refine Or.inl ⟨.inr (split5 X (2, x)), .inr (split5 X (3, x)), rfl, rfl, ?_⟩
          change betaTag (.inr (split5 X (2, x))) = betaTag (.inr (split5 X (3, x)))
          simp [betaTag]
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ hs1) (Relation.EqvGen.rel _ _ hs2)
    have hmid : PartitionMonoid.prodGraphStep (pbBeta X) (pGamma θ φ)
        (.mid (midED u)) (.mid (midED v)) := by
      refine Or.inr ⟨.inl (midED u), .inl (midED v), rfl, rfl, ?_⟩
      change gammaTargetRel θ φ (gammaCode (.inl (midED u))) (gammaCode (.inl (midED v)))
      cases u <;> cases v <;> simpa [midED, gammaCode, gammaTargetRel] using h
    exact Relation.EqvGen.trans _ _ _ (hlink u)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hmid)
        (Relation.EqvGen.symm _ _ (hlink v)))

private lemma nontrivial_partialBrauerSubmonoid (X : Type u) [Infinite X] :
    Nontrivial (partialBrauerSubmonoid X) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let disc : PartitionMonoid X := ⟨⊥⟩
  have hdisc_PB : disc ∈ partialBrauerSubmonoid X :=
    (isPartialBrauer_iff_atMostTwo disc).mpr fun u v _ huv _ ↦ Or.inl huv
  refine ⟨⟨⟨disc, hdisc_PB⟩, 1, fun h ↦ ?_⟩⟩
  have h1 : (1 : PartitionMonoid X).Rel (.inl x₀) (.inr x₀) := rfl
  have hval : disc = 1 := congrArg Subtype.val h
  rw [← hval] at h1
  cases h1

/-- Theorem `\label{thm:P_X}` (`main.tex:1413-1442`) for the partition monoid $\mathcal{P}_X$:
both the diagonal right act and the diagonal left act of $\mathcal{P}_X$ are monogenic, and
$D_r(\mathcal{P}_X) = D_l(\mathcal{P}_X) = 1$. -/
theorem partitionMonoid_diagonalActs_and_diameters (X : Type u) [Infinite X] :
    IsDiagonalRightMonogenic (PartitionMonoid X) ∧
      IsDiagonalLeftMonogenic (PartitionMonoid X) ∧
      rightDiameter (PartitionMonoid X) = 1 ∧
      leftDiameter (PartitionMonoid X) = 1 := by
  have hntPB := nontrivial_partialBrauerSubmonoid X
  obtain ⟨⟨a, b, hab⟩⟩ := hntPB
  have : Nontrivial (PartitionMonoid X) := ⟨⟨a.1, b.1, fun h ↦ hab (Subtype.ext h)⟩⟩
  obtain ⟨hrM, hrD⟩ := rightDiameter_eq_one_of_monoid_pair
    (u := pbAlpha X) (v := pbBeta X)
    (fun θ φ ↦ ⟨pGamma θ φ, pbAlpha_mul_pGamma θ φ, pbBeta_mul_pGamma θ φ⟩)
  obtain ⟨hlM, hlD⟩ := leftDiameter_eq_one_of_monoid_pair
    (u := star (pbAlpha X)) (v := star (pbBeta X)) fun θ φ ↦ by
      refine ⟨star (pGamma (star θ) (star φ)), ?_, ?_⟩
      · rw [← star_mul, pbAlpha_mul_pGamma, star_star]
      · rw [← star_mul, pbBeta_mul_pGamma, star_star]
  exact ⟨hrM, hlM, hrD, hlD⟩

/-- Theorem `\label{thm:P_X}` (`main.tex:1413-1442`) for the partial Brauer monoid
$\mathcal{PB}_X$: both the diagonal right act and the diagonal left act of $\mathcal{PB}_X$ are
monogenic, and $D_r(\mathcal{PB}_X) = D_l(\mathcal{PB}_X) = 1$. -/
theorem partialBrauerSubmonoid_diagonalActs_and_diameters (X : Type u) [Infinite X] :
    IsDiagonalRightMonogenic (partialBrauerSubmonoid X) ∧
      IsDiagonalLeftMonogenic (partialBrauerSubmonoid X) ∧
      rightDiameter (partialBrauerSubmonoid X) = 1 ∧
      leftDiameter (partialBrauerSubmonoid X) = 1 := by
  have : Nontrivial (partialBrauerSubmonoid X) := nontrivial_partialBrauerSubmonoid X
  let uR : partialBrauerSubmonoid X := ⟨pbAlpha X, pbAlpha_mem_partialBrauerSubmonoid X⟩
  let vR : partialBrauerSubmonoid X := ⟨pbBeta X, pbBeta_mem_partialBrauerSubmonoid X⟩
  obtain ⟨hrM, hrD⟩ := rightDiameter_eq_one_of_monoid_pair (u := uR) (v := vR) fun θ φ ↦
    ⟨⟨pGamma θ.1 φ.1, pGamma_mem_partialBrauerSubmonoid θ.2 φ.2⟩,
     Subtype.ext (pbAlpha_mul_pGamma θ.1 φ.1),
     Subtype.ext (pbBeta_mul_pGamma θ.1 φ.1)⟩
  let uL : partialBrauerSubmonoid X :=
    ⟨star (pbAlpha X), star_mem_partialBrauerSubmonoid (pbAlpha_mem_partialBrauerSubmonoid X)⟩
  let vL : partialBrauerSubmonoid X :=
    ⟨star (pbBeta X), star_mem_partialBrauerSubmonoid (pbBeta_mem_partialBrauerSubmonoid X)⟩
  obtain ⟨hlM, hlD⟩ := leftDiameter_eq_one_of_monoid_pair (u := uL) (v := vL) fun θ φ ↦ by
    let gPB : partialBrauerSubmonoid X :=
      ⟨star (pGamma (star θ.1) (star φ.1)),
       star_mem_partialBrauerSubmonoid (pGamma_mem_partialBrauerSubmonoid
         (star_mem_partialBrauerSubmonoid θ.2) (star_mem_partialBrauerSubmonoid φ.2))⟩
    refine ⟨gPB, Subtype.ext ?_, Subtype.ext ?_⟩
    · change star (pGamma (star θ.1) (star φ.1)) * star (pbAlpha X) = θ.1
      rw [← star_mul, pbAlpha_mul_pGamma, star_star]
    · change star (pGamma (star θ.1) (star φ.1)) * star (pbBeta X) = φ.1
      rw [← star_mul, pbBeta_mul_pGamma, star_star]
  exact ⟨hrM, hlM, hrD, hlD⟩

/-! ### Master Summary of Table 1 (`\label{table:results}`, `main.tex:128-159`) and Witnesses -/

/-- Complete master summary of Table 1 (`\label{table:results}`, `main.tex:128-159`) across all
main semigroups and monoids on an arbitrary infinite set `X`. -/
theorem table1_master_diameters (X : Type u) [Infinite X] :
    (rightDiameter (BinaryRel X) = 1 ∧ leftDiameter (BinaryRel X) = 1) ∧
    (rightDiameter (PartitionMonoid X) = 1 ∧ leftDiameter (PartitionMonoid X) = 1) ∧
    (rightDiameter (partialBrauerSubmonoid X) = 1 ∧ leftDiameter (partialBrauerSubmonoid X) = 1) ∧
    (rightDiameter (BinaryRel.PartialTransf X) = 1 ∧ leftDiameter (BinaryRel.PartialTransf X) = 1) ∧
    (rightDiameter (PartialPerm X) = 2 ∧ leftDiameter (PartialPerm X) = 2) ∧
    (rightDiameter (Transf X) = 1 ∧ leftDiameter (Transf X) = 1) ∧
    (rightDiameter (symSubmonoid X) = ⊤ ∧ leftDiameter (symSubmonoid X) = ⊤) ∧
    (rightDiameter (higginsSubmonoid X) = 1 ∧ leftDiameter (higginsSubmonoid X) = ⊤) ∧
    (rightDiameter (kSubmonoid X) = ⊤ ∧ leftDiameter (kSubmonoid X) = ⊤) ∧
    (rightDiameter (finiteToOneSubmonoid X) = 1 ∧ leftDiameter (finiteToOneSubmonoid X) = ⊤) ∧
    (rightDiameter (nonSurjSubsemigroup X) = 2 ∧ leftDiameter (nonSurjSubsemigroup X) = ⊤) ∧
    (rightDiameter (nonInjSubsemigroup X) = ⊤ ∧ leftDiameter (nonInjSubsemigroup X) = 2) ∧
    (rightDiameter (injSubmonoid X) = 4 ∧ leftDiameter (injSubmonoid X) = ⊤) ∧
    (rightDiameter (baerLevi X) = 3 ∧ leftDiameter (baerLevi X) = ⊤) ∧
    (rightDiameter (baerLeviWithOne X) = 3 ∧ leftDiameter (baerLeviWithOne X) = ⊤) ∧
    (rightDiameter (symUnionBaerLevi X) = 4 ∧ leftDiameter (symUnionBaerLevi X) = ⊤) ∧
    (rightDiameter (surjSubmonoid X) = ⊤ ∧ leftDiameter (surjSubmonoid X) = 4) ∧
    (rightDiameter (dualBaerLevi X) = ⊤ ∧ leftDiameter (dualBaerLevi X) = 2) ∧
    (rightDiameter (dualBaerLeviWithOne X) = ⊤ ∧ leftDiameter (dualBaerLeviWithOne X) = 3) ∧
    (rightDiameter (symUnionDualBaerLevi X) = ⊤ ∧ leftDiameter (symUnionDualBaerLevi X) = 4) := by
  obtain ⟨hSymL, hFinL, hInjL, hBL1L, hSymBLL, hHL, hKL⟩ := higgins_family_not_isLeftUniversalFG X
  have hBL_left : leftDiameter (baerLevi X) = ⊤ :=
    (not_isLeftUniversalFG_of_aleph0_transitive_le_higginsSubmonoid (S := baerLevi X)
      (fun _ hα ↦ injSubmonoid_le_higginsSubmonoid X hα.1)
      (isCardTransitive_iff_forall_le.mp (isCardTransitive_baerLevi X) ℵ₀
        (Cardinal.aleph0_le_mk X))).2
  exact ⟨(binaryRel_diagonalActs_and_diameters X).2.2,
    (partitionMonoid_diagonalActs_and_diameters X).2.2,
    (partialBrauerSubmonoid_diagonalActs_and_diameters X).2.2,
    (partialTransf_diagonalActs_and_diameters X).2.2,
    (partialPerm_diagonalActs_and_diameters X).2.2,
    (transf_diagonalActs_and_diameters X).2.2,
    ⟨(symSubmonoid_not_isRightUniversalFG X).2.2, hSymL.2⟩,
    ⟨(higginsSubmonoid_diagonalRight_and_diameter X).2.2, hHL.2⟩,
    ⟨(kSubmonoid_not_isRightUniversalFG X).2.2, hKL.2⟩,
    ⟨(finiteToOneSubmonoid_diagonalRight_and_diameter X).2, hFinL.2⟩,
    ⟨(rightDiameter_nonSurjSubsemigroup X).2.2, (nonSurjSubsemigroup_not_isLeftIdealFG X).2.2⟩,
    ⟨(nonInjSubsemigroup_not_isRightIdealFG X).2.2, (leftDiameter_nonInjSubsemigroup X).2.2⟩,
    ⟨(rightDiameter_injSubmonoid X).2, hInjL.2⟩, ⟨(rightDiameter_baerLevi X).2, hBL_left⟩,
    ⟨(rightDiameter_baerLeviWithOne X).2, hBL1L.2⟩,
    ⟨(rightDiameter_symUnionBaerLevi X).2, hSymBLL.2⟩,
    ⟨(surjSubmonoid_not_isRightUniversalFG X).2.2, (leftDiameter_surjSubmonoid X).2⟩,
    ⟨(dualBaerLeviSubsemigroup_not_isRightIdealFG X (#X) (Cardinal.aleph0_le_mk X) le_rfl).2.2,
      (leftDiameter_dualBaerLevi X).2.2⟩,
    ⟨(dualBaerLeviWithOne_not_isRightUniversalFG X).2.2, (leftDiameter_dualBaerLeviWithOne X).2⟩,
    ⟨(symUnionDualBaerLevi_not_isRightUniversalFG X).2.2, (leftDiameter_symUnionDualBaerLevi X).2⟩⟩

/-- Concrete non-degenerate instantiation of Table 1 on `X = ℕ`. -/
theorem table1_witness_nat :
    rightDiameter (PartitionMonoid ℕ) = 1 ∧ leftDiameter (partialBrauerSubmonoid ℕ) = 1 ∧
    rightDiameter (injSubmonoid ℕ) = 4 ∧ rightDiameter (baerLevi ℕ) = 3 ∧
    leftDiameter (surjSubmonoid ℕ) = 4 ∧ leftDiameter (dualBaerLevi ℕ) = 2 ∧
    leftDiameter (dualBaerLeviWithOne ℕ) = 3 := by
  have h := table1_master_diameters ℕ
  exact ⟨h.2.1.1, h.2.2.1.2, h.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2⟩

/-- Concrete instantiation of $\mathcal{BL}_{X,q}$ and $\mathcal{DBL}_{X,q}$
($\aleph_0 \le q < |X|$) on `X = Set ℕ` with `q = ℵ₀`. -/
theorem table1_witness_set_nat_strict_q :
    rightDiameter (baerLeviSubsemigroup (Set ℕ) ℵ₀ le_rfl) = ⊤ ∧
    leftDiameter (baerLeviSubsemigroup (Set ℕ) ℵ₀ le_rfl) = ⊤ ∧
    rightDiameter (dualBaerLeviSubsemigroup (Set ℕ) ℵ₀ le_rfl) = ⊤ ∧
    leftDiameter (dualBaerLeviSubsemigroup (Set ℕ) ℵ₀ le_rfl) = ⊤ := by
  have : Infinite (Set ℕ) := Infinite.of_injective (fun n : ℕ ↦ ({n} : Set ℕ))
    fun _ _ h ↦ Set.singleton_injective h
  have hlt : (ℵ₀ : Cardinal.{0}) < #(Set ℕ) := by
    by_contra hge; push Not at hge
    obtain ⟨f⟩ := (Cardinal.le_def (Set ℕ) ℕ).mp (hge.trans_eq Cardinal.mk_nat.symm)
    let D : Set ℕ := { n : ℕ | ∀ A : Set ℕ, f A = n → n ∉ A }
    have hD : f D ∈ D ↔ f D ∉ D :=
      ⟨fun h ↦ h D rfl, fun h A hA ↦ by obtain rfl := f.injective hA; exact h⟩
    exact (em (f D ∈ D)).elim (fun hm ↦ hD.mp hm hm) fun hm ↦ hm (hD.mpr hm)
  have hBL_R := (baerLeviSubsemigroup_not_isRightUniversalFG_of_lt (Set ℕ) ℵ₀ le_rfl hlt).2.2
  have hBL_L := (not_isLeftUniversalFG_of_aleph0_transitive_le_higginsSubmonoid
    (S := baerLeviSubsemigroup (Set ℕ) ℵ₀ le_rfl)
    (fun _ hα ↦ injSubmonoid_le_higginsSubmonoid (Set ℕ) hα.1)
    (isCardTransitive_iff_forall_le.mp
      (isCardTransitive_baerLeviSubsemigroup (Set ℕ) ℵ₀ le_rfl hlt.le) ℵ₀ hlt.le)).2
  have hDBL_R :=
    (dualBaerLeviSubsemigroup_not_isRightIdealFG (Set ℕ) ℵ₀ le_rfl hlt.le).2.2
  have hDBL_L := (dualBaerLeviSubsemigroup_not_isLeftUniversalFG_of_lt (Set ℕ) ℵ₀ le_rfl hlt).2.2
  exact ⟨hBL_R, hBL_L, hDBL_R, hDBL_L⟩

end Papers.arxiv_2310_07655
