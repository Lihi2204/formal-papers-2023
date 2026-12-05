module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Brinke, Erich Grädel, Lovro
   Mrkonjić, "Ehrenfeucht-Fra\"iss\'e Games in Semiring Semantics", arXiv:2308.04910 (v1),
   https://arxiv.org/abs/2308.04910v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.WellQuasiOrder
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2308_04910.Defs

/-! # Provenance Semirings
Finitary and infinitary provenance semirings `ℕ[X]`, `𝔹[X]`, `𝕎[X]`, `PosBool[X]`, `𝕊[X]`, and
`𝕊^∞[X]` from Sections 2, 3.1, and 4.1 of Brinke, Grädel, and Mrkonjić (`arXiv:2308.04910v1`). -/

public section
namespace Papers.arxiv_2308_04910
universe u w w' s

private lemma constMult_self {S : Type s} (a : S) (k : ℕ∞) : constMult a k a = k := by
  rw [constMult_def]; simp
private lemma constMult_of_ne {S : Type s} {a x : S} (k : ℕ∞) (h : x ≠ a) :
    constMult a k x = 0 := by rw [constMult_def]; simp [h]
private lemma fiberMult_ne_zero_iff {S : Type s} {ι : Type w} (f : ι → S) (a : S) :
    fiberMult f a ≠ 0 ↔ ∃ i : ι, f i = a := by
  rw [fiberMult_def, ne_eq, ENat.card_eq_zero_iff_empty, not_isEmpty_iff]
  exact ⟨fun ⟨⟨i, hi⟩⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i, hi⟩⟩⟩
private lemma exists_inj_of_card_le_enatCard {α : Type*} [Fintype α] {β : Type*}
    (h : (Fintype.card α : ℕ∞) ≤ ENat.card β) : ∃ g : α → β, Function.Injective g := by
  by_cases hfin : Finite β
  · let _ := Fintype.ofFinite β
    exact let ⟨e⟩ := Function.Embedding.nonempty_of_card_le (by simpa using h); ⟨e, e.injective⟩
  · have _ : Infinite β := not_finite_iff_infinite.mp hfin
    let eα := Fintype.equivFin α; let eβ := Infinite.natEmbedding β
    exact ⟨fun a ↦ eβ (eα a).1, fun _ _ heq ↦ eα.injective (Fin.ext (eβ.injective heq))⟩
private lemma exists_fiber_inj {S : Type*} [DecidableEq S] {ι₁ : Type w} {ι₂ : Type w'}
    (f₁ : ι₁ → S) (f₂ : ι₂ → S) (I₀ : Finset ι₁)
    (hle : ∀ p : S, (Fintype.card {u : I₀ // f₁ u.1 = p} : ℕ∞) ≤ fiberMult f₂ p) :
    ∃ φ : I₀ → ι₂, Function.Injective φ ∧ ∀ u : I₀, f₂ (φ u) = f₁ u.1 := by
  choose emb hemb using fun p : S ↦
    exists_inj_of_card_le_enatCard (by simpa [fiberMult_def] using hle p)
  have hΨ {p₁ p₂} {x₁ : {u : I₀ // f₁ u.1 = p₁}} {x₂ : {u : I₀ // f₁ u.1 = p₂}} (hp : p₁ = p₂)
      (hv : (emb p₁ x₁).1 = (emb p₂ x₂).1) : x₁.1 = x₂.1 := by
    subst hp; exact congrArg Subtype.val (hemb p₁ (Subtype.ext hv))
  exact ⟨fun u ↦ (emb (f₁ u.1) ⟨u, rfl⟩).1, fun u₁ u₂ heq ↦ hΨ
    (((emb (f₁ u₁.1) ⟨u₁, rfl⟩).2).symm.trans ((congrArg f₂ heq).trans
      (emb (f₁ u₂.1) ⟨u₂, rfl⟩).2)) heq, fun u ↦ (emb (f₁ u.1) ⟨u, rfl⟩).2⟩
private lemma card_sub_le_fiberMult {S : Type*} {ι : Type w} [DecidableEq S] (f : ι → S)
    (I₀ : Finset ι) (p : S) : (Fintype.card {u : I₀ // f u.1 = p} : ℕ∞) ≤ fiberMult f p := by
  rw [fiberMult_def]; refine le_of_eq_of_le (by simp) (ENat.card_le_card_of_injective
    (f := fun u : {u : I₀ // f u.1 = p} ↦ (⟨u.1.1, u.2⟩ : {i : ι // f i = p})) ?_)
  rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h; cases h; rfl
private lemma exists_finset_prod_eq_of_fiberMult_eq {M : Type*} [CommMonoid M]
    {ι₁ : Type w} {ι₂ : Type w'} (f₁ : ι₁ → M) (f₂ : ι₂ → M) (hμ : fiberMult f₁ = fiberMult f₂)
    (s : Finset ι₁) : ∃ t : Finset ι₂, ∏ j ∈ t, f₂ j = ∏ i ∈ s, f₁ i := by
  classical
  obtain ⟨φ, hφ_inj, hφ_val⟩ := exists_fiber_inj f₁ f₂ s fun p ↦ hμ ▸ card_sub_le_fiberMult f₁ s p
  refine ⟨Finset.univ.map ⟨φ, hφ_inj⟩, ?_⟩; rw [Finset.prod_map]
  exact (Finset.prod_congr rfl fun u _ ↦ hφ_val u).trans (Finset.prod_coe_sort s f₁)

section UnionHelpers
variable {S : Type s} {α : Type*} (c : S → Set α)
private lemma mem_iUnion_fiberMult {ι : Type w} (f : ι → S) (x : α) :
    x ∈ (⋃ a : {p : S // fiberMult f p ≠ 0}, c a.1) ↔ ∃ i, x ∈ c (f i) := by
  simp only [Set.mem_iUnion, Subtype.exists, fiberMult_ne_zero_iff]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨f i, ⟨i, rfl⟩, hx⟩⟩
private lemma iUnion_constMult_zero [Zero S] (h0 : c 0 = ∅) (k : ℕ∞) :
    (⋃ a : {p : S // constMult 0 k p ≠ 0}, c a.1) = ∅ :=
  Set.iUnion_eq_empty.mpr fun ⟨a, ha⟩ ↦ by
    rw [constMult_def] at ha; split_ifs at ha with h; exacts [h ▸ h0, absurd rfl ha]
private lemma iUnion_constMult_of_ne_zero (a : S) {k : ℕ∞} (hk : k ≠ 0) :
    (⋃ b : {p : S // constMult a k p ≠ 0}, c b.1) = c a := by ext; simp [constMult_def, hk]
private lemma iUnion_add_ne_zero (μ₁ μ₂ : S → ℕ∞) : (⋃ a : {p : S // (μ₁ + μ₂) p ≠ 0}, c a.1) =
    (⋃ a : {p : S // μ₁ p ≠ 0}, c a.1) ∪ ⋃ a : {p : S // μ₂ p ≠ 0}, c a.1 := by
  ext; simp only [Set.mem_union, Set.mem_iUnion, Subtype.exists, Pi.add_apply, ne_eq, add_eq_zero,
    not_and_or]; aesop
private lemma iUnion_fiberMult_constMult (mkS : (S → ℕ∞) → S)
    (hmk : ∀ μ, c (mkS μ) = ⋃ a : {p : S // μ p ≠ 0}, c a.1) (μ : S → ℕ∞) :
    (⋃ a : {p : S // μ p ≠ 0}, c a.1) =
      ⋃ a : {p : S // fiberMult (fun b : S ↦ mkS (constMult b (μ b))) p ≠ 0}, c a.1 := by
  ext; rw [mem_iUnion_fiberMult]; simp [hmk, constMult_def]
private lemma msum_fin_of_union [AddCommMonoid S] (hc : Function.Injective c) (h0 : c 0 = ∅)
    (hadd : ∀ p q, c (p + q) = c p ∪ c q) {n : ℕ} (f : Fin n → S) (lhs : S)
    (hl : c lhs = ⋃ a : {p : S // fiberMult f p ≠ 0}, c a.1) : lhs = ∑ i, f i := by
  refine hc (hl.trans <| Set.ext fun x ↦ (mem_iUnion_fiberMult c f x).trans ?_)
  suffices ∀ A : Finset (Fin n), x ∈ c (∑ i ∈ A, f i) ↔ ∃ i ∈ A, x ∈ c (f i) by
    simpa using (this Finset.univ).symm
  intro A; exact Finset.induction_on A (by simp [h0]) fun a A ha ih ↦ by
    simp [Finset.sum_insert ha, hadd, ih]
private lemma msum_mono_of_union {ι : Type w} {f g : ι → S} (h : ∀ i, c (f i) ⊆ c (g i)) :
    (⋃ a : {p : S // fiberMult f p ≠ 0}, c a.1) ⊆ ⋃ a : {p : S // fiberMult g p ≠ 0}, c a.1 :=
  fun x hx ↦ let ⟨i, hi⟩ := (mem_iUnion_fiberMult c f x).mp hx
    (mem_iUnion_fiberMult c g x).mpr ⟨i, h i hi⟩
private lemma canonicallyOrdered_of_union [AddCommMonoid S] [PartialOrder S]
    (hc : Function.Injective c) (hadd : ∀ a b, c (a + b) = c a ∪ c b)
    (hle : ∀ {a b}, a ≤ b ↔ c a ⊆ c b) : CanonicallyOrderedAdd S where
  exists_add_of_le {_ b} h :=
    ⟨b, hc ((hadd _ b).trans (Set.union_eq_self_of_subset_left (hle.mp h))).symm⟩
  le_add_self _ _ := hle.mpr fun _ hm ↦ (hadd _ _).symm ▸ Or.inr hm
  le_self_add _ _ := hle.mpr fun _ hm ↦ (hadd _ _).symm ▸ Or.inl hm
private lemma nontrivial_of_mem_one [Zero S] [One S] (h0 : c 0 = ∅) (x : α) (h1 : x ∈ c 1) :
    Nontrivial S := ⟨⟨0, 1, fun h ↦ Set.notMem_empty x (h0 ▸ h ▸ h1)⟩⟩
end UnionHelpers

section AbsorptiveHelpers
private def absorptiveMul {M : Type*} [Add M] [LE M] (P Q : Set M) : Set M :=
  {u | ∃ m₁ ∈ P, ∃ m₂ ∈ Q, m₁ + m₂ ≤ u}
private lemma absorptiveMul_comm {M : Type*} [AddCommMonoid M] [LE M] (P Q : Set M) :
    absorptiveMul P Q = absorptiveMul Q P :=
  Set.ext fun _ ↦ ⟨fun ⟨m₁, hm₁, m₂, hm₂, h⟩ ↦ ⟨m₂, hm₂, m₁, hm₁, add_comm m₂ m₁ ▸ h⟩,
    fun ⟨m₂, hm₂, m₁, hm₁, h⟩ ↦ ⟨m₁, hm₁, m₂, hm₂, add_comm m₁ m₂ ▸ h⟩⟩
variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [CanonicallyOrderedAdd M]
private lemma absorptiveMul_assoc (P Q R : Set M) :
    absorptiveMul (absorptiveMul P Q) R = absorptiveMul P (absorptiveMul Q R) :=
  Set.ext fun _ ↦ ⟨fun ⟨_, ⟨m₁, hm₁, m₂, hm₂, h12⟩, m₃, hm₃, h123⟩ ↦
      ⟨m₁, hm₁, m₂ + m₃, ⟨m₂, hm₂, m₃, hm₃, le_rfl⟩,
        (add_assoc m₁ m₂ m₃ ▸ add_le_add h12 le_rfl).trans h123⟩,
    fun ⟨m₁, hm₁, _, ⟨m₂, hm₂, m₃, hm₃, h23⟩, h123⟩ ↦
      ⟨m₁ + m₂, ⟨m₁, hm₁, m₂, hm₂, le_rfl⟩, m₃, hm₃,
        ((add_assoc m₁ m₂ m₃).symm ▸ add_le_add le_rfl h23).trans h123⟩⟩
private lemma univ_absorptiveMul {P : Set M} (hP : IsUpperSet P) : absorptiveMul Set.univ P = P :=
  Set.ext fun u ↦ ⟨fun ⟨_, _, m₂, hm₂, h⟩ ↦ hP (le_add_self.trans h) hm₂,
    fun hu ↦ ⟨0, trivial, u, hu, by simp⟩⟩
private lemma absorptiveMul_univ {P : Set M} (hP : IsUpperSet P) : absorptiveMul P Set.univ = P :=
  (absorptiveMul_comm P Set.univ).trans (univ_absorptiveMul hP)
private lemma absorptive_union_self {P : Set M} (hP : IsUpperSet P) (Q : Set M) :
    P ∪ absorptiveMul P Q = P := Set.ext fun _ ↦
  ⟨fun h ↦ h.elim id fun ⟨_m₁, hm₁, _, _, hle⟩ ↦ hP (le_self_add.trans hle) hm₁, Or.inl⟩
end AbsorptiveHelpers

/-! ### Universal polynomial provenance semiring `ℕ[X]` -/
/-- The universal provenance semiring `ℕ[X]` of multivariate polynomials over `ℕ`. -/
@[ext] structure NatPolySemiring (X : Type u) where
  /-- Underlying multivariate polynomial over `ℕ`. -/
  poly : MvPolynomial X ℕ
namespace NatPolySemiring
section
variable {X : Type u}
noncomputable instance instZero : Zero (NatPolySemiring X) := ⟨⟨0⟩⟩
noncomputable instance instOne : One (NatPolySemiring X) := ⟨⟨1⟩⟩
noncomputable instance instAdd : Add (NatPolySemiring X) := ⟨fun p q ↦ ⟨p.poly + q.poly⟩⟩
noncomputable instance instMul : Mul (NatPolySemiring X) := ⟨fun p q ↦ ⟨p.poly * q.poly⟩⟩
noncomputable instance instSMul : SMul ℕ (NatPolySemiring X) := ⟨fun n p ↦ ⟨n • p.poly⟩⟩
noncomputable instance instPow : Pow (NatPolySemiring X) ℕ := ⟨fun p n ↦ ⟨p.poly ^ n⟩⟩
noncomputable instance instNatCast : NatCast (NatPolySemiring X) := ⟨fun n ↦ ⟨n⟩⟩
noncomputable instance instCommSemiring : CommSemiring (NatPolySemiring X) :=
  Function.Injective.commSemiring poly (fun _ _ ↦ NatPolySemiring.ext)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
instance instPartialOrder : PartialOrder (NatPolySemiring X) where
  le p q := ∀ m, p.poly.coeff m ≤ q.poly.coeff m
  le_refl _ _ := le_rfl; le_trans _ _ _ h₁ h₂ m := (h₁ m).trans (h₂ m)
  le_antisymm _ _ h₁ h₂ :=
    NatPolySemiring.ext (MvPolynomial.ext _ _ fun m ↦ le_antisymm (h₁ m) (h₂ m))
@[simp] theorem zero_poly : (0 : NatPolySemiring X).poly = 0 := by rfl
@[simp] theorem one_poly : (1 : NatPolySemiring X).poly = 1 := by rfl
@[simp] theorem add_poly (p q : NatPolySemiring X) : (p + q).poly = p.poly + q.poly := by rfl
@[simp] theorem mul_poly (p q : NatPolySemiring X) : (p * q).poly = p.poly * q.poly := by rfl
theorem nsmul_poly (n : ℕ) (p : NatPolySemiring X) : (n • p).poly = n • p.poly := by rfl
@[simp] theorem pow_poly (p : NatPolySemiring X) (n : ℕ) : (p ^ n).poly = p.poly ^ n := by rfl
@[simp] theorem natCast_poly (n : ℕ) : (n : NatPolySemiring X).poly = n := by rfl
@[simp] theorem le_iff {p q : NatPolySemiring X} :
    p ≤ q ↔ ∀ m, p.poly.coeff m ≤ q.poly.coeff m := by rfl
/-- Constant semiring embedding `ℕ →+* ℕ[X]`. -/
noncomputable def C : ℕ →+* NatPolySemiring X :=
  ⟨⟨⟨fun n ↦ ⟨MvPolynomial.C n⟩, NatPolySemiring.ext MvPolynomial.C_1⟩,
    fun _ _ ↦ NatPolySemiring.ext MvPolynomial.C_mul⟩, NatPolySemiring.ext MvPolynomial.C_0,
    fun _ _ ↦ NatPolySemiring.ext MvPolynomial.C_add⟩
theorem C_poly (n : ℕ) : (C (X := X) n).poly = MvPolynomial.C n := by rfl
/-- Evaluation homomorphism `ℕ[X] →+* ℕ` induced by `v : X → ℕ`. -/
noncomputable def evalHom (v : X → ℕ) : NatPolySemiring X →+* ℕ :=
  ⟨⟨⟨fun p ↦ MvPolynomial.eval v p.poly, map_one _⟩, fun p q ↦ map_mul _ p.poly q.poly⟩,
    map_zero _, fun p q ↦ map_add _ p.poly q.poly⟩
theorem evalHom_def (v : X → ℕ) (p : NatPolySemiring X) :
    evalHom v p = MvPolynomial.eval v p.poly := by rfl
theorem evalHom_C (v : X → ℕ) (n : ℕ) : evalHom v (C n) = n := MvPolynomial.eval_C n
end
section
variable {V : Type u}
/-- Indeterminate generator `x` in `ℕ[X]`. -/
noncomputable def X (x : V) : NatPolySemiring V := ⟨MvPolynomial.X x⟩
@[simp] theorem X_poly (x : V) : (X x).poly = MvPolynomial.X x := by rfl
@[simp] theorem evalHom_X (v : V → ℕ) (x : V) : evalHom v (X x) = v x := MvPolynomial.eval_X x
instance instCanonicallyOrderedAdd : CanonicallyOrderedAdd (NatPolySemiring V) where
  exists_add_of_le {a b} h := by
    classical
    refine ⟨⟨∑ m ∈ b.poly.support, MvPolynomial.monomial m (b.poly.coeff m - a.poly.coeff m)⟩,
      NatPolySemiring.ext (MvPolynomial.ext _ _ fun m ↦ ?_)⟩
    rw [add_poly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']; split_ifs with hm
    · exact (Nat.add_sub_of_le (h m)).symm
    · have hb0 := MvPolynomial.notMem_support_iff.mp hm
      simp [hb0, Nat.eq_zero_of_le_zero (hb0 ▸ h m)]
  le_add_self _ _ _ := by rw [add_poly, AddMonoidAlgebra.coeff_add]; exact Nat.le_add_left _ _
  le_self_add _ _ _ := by rw [add_poly, AddMonoidAlgebra.coeff_add]; exact Nat.le_add_right _ _
instance instNontrivial : Nontrivial (NatPolySemiring V) :=
  ⟨⟨0, 1, fun h ↦ by simpa using congrArg (fun p : NatPolySemiring V ↦ p.poly.coeff 0) h⟩⟩
end
end NatPolySemiring

/-! ### Free additively idempotent polynomial semiring `𝔹[X]` -/
/-- The Boolean-coefficient polynomial provenance semiring `𝔹[X]` of finite sets of monomials. -/
@[ext] structure BoolPolySemiring (X : Type u) where
  /-- Finite support of monomials `X →₀ ℕ`. -/
  monoms : Finset (X →₀ ℕ)
namespace BoolPolySemiring
variable {X : Type u}
instance instZero : Zero (BoolPolySemiring X) := ⟨⟨∅⟩⟩
instance instOne : One (BoolPolySemiring X) := ⟨⟨{0}⟩⟩
noncomputable instance instAdd : Add (BoolPolySemiring X) :=
  ⟨fun p q ↦ by classical exact ⟨p.monoms ∪ q.monoms⟩⟩
noncomputable instance instMul : Mul (BoolPolySemiring X) :=
  ⟨fun p q ↦ by classical exact ⟨Finset.image₂ (· + ·) p.monoms q.monoms⟩⟩
@[simp] theorem notMem_zero (m : X →₀ ℕ) : m ∉ (0 : BoolPolySemiring X).monoms :=
  Finset.notMem_empty m
@[simp] theorem mem_one (m : X →₀ ℕ) : m ∈ (1 : BoolPolySemiring X).monoms ↔ m = 0 :=
  Finset.mem_singleton
@[simp] theorem mem_add (p q : BoolPolySemiring X) (m : X →₀ ℕ) :
    m ∈ (p + q).monoms ↔ m ∈ p.monoms ∨ m ∈ q.monoms := by classical exact Finset.mem_union
@[simp] theorem mem_mul (p q : BoolPolySemiring X) (m : X →₀ ℕ) :
    m ∈ (p * q).monoms ↔ ∃ a ∈ p.monoms, ∃ b ∈ q.monoms, a + b = m := by
  classical exact Finset.mem_image₂
noncomputable instance instCommSemiring : CommSemiring (BoolPolySemiring X) where
  add_assoc _ _ _ := (by ext; simp [or_assoc]); add_comm _ _ := (by ext; simp [or_comm])
  zero_add _ := (by ext; simp); add_zero _ := (by ext; simp); nsmul := nsmulRec; npow := npowRec
  mul_assoc _ _ _ := by
    ext; simp only [mem_mul]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩
      exact ⟨u, hu, v + w, ⟨v, hv, w, hw, rfl⟩, (add_assoc u v w).symm⟩
    · rintro ⟨u, hu, _, ⟨v, hv, w, hw, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, w, hw, add_assoc u v w⟩
  one_mul _ := (by ext; simp); mul_one _ := (by ext; simp)
  zero_mul _ := (by ext; simp); mul_zero _ := (by ext; simp)
  left_distrib _ _ _ := (by ext; simp; aesop); right_distrib _ _ _ := (by ext; simp; aesop)
  mul_comm _ _ := by
    ext; simp only [mem_mul]; exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, add_comm v u ▸ h⟩,
      fun ⟨v, hv, u, hu, h⟩ ↦ ⟨u, hu, v, hv, add_comm u v ▸ h⟩⟩
instance instPartialOrder : PartialOrder (BoolPolySemiring X) :=
  PartialOrder.lift monoms fun _ _ ↦ BoolPolySemiring.ext
@[simp] theorem le_iff {p q : BoolPolySemiring X} : p ≤ q ↔ p.monoms ⊆ q.monoms := by rfl
instance instCanonicallyOrderedAdd : CanonicallyOrderedAdd (BoolPolySemiring X) where
  exists_add_of_le {_ b} h := ⟨b, by
    ext m; simp only [mem_add]; exact ⟨Or.inr, fun hm ↦ hm.elim (fun ha ↦ h ha) id⟩⟩
  le_add_self a b _ hm := (mem_add b a _).mpr (Or.inr hm)
  le_self_add a b _ hm := (mem_add a b _).mpr (Or.inl hm)
instance instNontrivial : Nontrivial (BoolPolySemiring X) :=
  ⟨⟨0, 1, fun h ↦ by have hm : (0 : X →₀ ℕ) ∈ (1 : BoolPolySemiring X).monoms := by simp
                     simp [← h] at hm⟩⟩
end BoolPolySemiring
theorem isAddIdempotent_boolPolySemiring (X : Type u) : IsAddIdempotent (BoolPolySemiring X) :=
  isAddIdempotent_iff.mpr fun _ ↦ by ext; simp

/-! ### The Why-semiring `𝕎[X]` -/
/-- The Why-semiring `𝕎[X]` whose elements are sets of variable subsets. -/
@[ext] structure WhySemiring (X : Type u) where
  /-- Underlying family of finite variable subsets. -/
  sets : Set (Finset X)
namespace WhySemiring
variable {X : Type u}
noncomputable instance instFintype [Fintype X] : Fintype (WhySemiring X) := by
  classical exact Fintype.ofEquiv (Set (Finset X)) ⟨mk, sets, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instZero : Zero (WhySemiring X) := ⟨⟨∅⟩⟩
instance instOne : One (WhySemiring X) := ⟨⟨{∅}⟩⟩
instance instAdd : Add (WhySemiring X) := ⟨fun p q ↦ ⟨p.sets ∪ q.sets⟩⟩
instance instMul : Mul (WhySemiring X) :=
  ⟨fun p q ↦ ⟨{s | ∃ a ∈ p.sets, ∃ b ∈ q.sets, (↑s : Set X) = (↑a : Set X) ∪ (↑b : Set X)}⟩⟩
/-- Indeterminate generator `{{x}}` in `𝕎[X]`. -/
def var (x : X) : WhySemiring X := ⟨{{x}}⟩
@[simp] theorem notMem_zero (s : Finset X) : s ∉ (0 : WhySemiring X).sets := Set.notMem_empty s
@[simp] theorem mem_one (s : Finset X) : s ∈ (1 : WhySemiring X).sets ↔ s = ∅ :=
  Set.mem_singleton_iff
@[simp] theorem mem_add (p q : WhySemiring X) (s : Finset X) :
    s ∈ (p + q).sets ↔ s ∈ p.sets ∨ s ∈ q.sets := Set.mem_union s p.sets q.sets
@[simp] theorem mem_mul (p q : WhySemiring X) (s : Finset X) : s ∈ (p * q).sets ↔
    ∃ a ∈ p.sets, ∃ b ∈ q.sets, (↑s : Set X) = (↑a : Set X) ∪ (↑b : Set X) := by rfl
@[simp] theorem mem_var (x : X) (s : Finset X) : s ∈ (var x).sets ↔ s = {x} := Set.mem_singleton_iff
theorem mem_mul_union [DecidableEq X] (p q : WhySemiring X) (s : Finset X) :
    s ∈ (p * q).sets ↔ ∃ a ∈ p.sets, ∃ b ∈ q.sets, s = a ∪ b := by
  simp only [mem_mul, ← Finset.coe_union, Finset.coe_inj]
instance instCommSemiring : CommSemiring (WhySemiring X) where
  add_assoc _ _ _ := (by ext; simp [or_assoc]); add_comm _ _ := (by ext; simp [or_comm])
  zero_add _ := (by ext; simp); add_zero _ := (by ext; simp); nsmul := nsmulRec; npow := npowRec
  mul_assoc _ _ _ := by
    classical
    ext; simp only [mem_mul_union]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩
      exact ⟨u, hu, v ∪ w, ⟨v, hv, w, hw, rfl⟩, Finset.union_assoc u v w⟩
    · rintro ⟨u, hu, _, ⟨v, hv, w, hw, rfl⟩, rfl⟩
      exact ⟨u ∪ v, ⟨u, hu, v, hv, rfl⟩, w, hw, (Finset.union_assoc u v w).symm⟩
  one_mul _ := (by ext; simp); mul_one _ := (by ext; simp)
  zero_mul _ := (by ext; simp); mul_zero _ := (by ext; simp)
  left_distrib _ _ _ := (by ext; simp; aesop); right_distrib _ _ _ := (by ext; simp; aesop)
  mul_comm _ _ := by
    ext; simp only [mem_mul]
    exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, Set.union_comm (↑u : Set X) (↑v : Set X) ▸ h⟩,
      fun ⟨v, hv, u, hu, h⟩ ↦ ⟨u, hu, v, hv, Set.union_comm (↑v : Set X) (↑u : Set X) ▸ h⟩⟩
instance instPartialOrder : PartialOrder (WhySemiring X) :=
  PartialOrder.lift sets fun _ _ ↦ WhySemiring.ext
@[simp] theorem le_iff {p q : WhySemiring X} : p ≤ q ↔ p.sets ⊆ q.sets := by rfl
instance instCanonicallyOrderedAdd : CanonicallyOrderedAdd (WhySemiring X) := by
  exact canonicallyOrdered_of_union sets (fun _ _ ↦ WhySemiring.ext) (fun _ _ ↦ rfl) le_iff
instance instNontrivial : Nontrivial (WhySemiring X) := by
  exact nontrivial_of_mem_one sets rfl ∅ rfl
/-- For `|X| ≥ 2`, `𝕎[X]` is not fully idempotent since `(x + y)(x + y) = x + xy + y ≠ x + y`. -/
theorem not_isFullyIdempotent_of_nontrivial [Nontrivial X] :
    ¬ IsFullyIdempotent (WhySemiring X) := by
  classical
  rw [isFullyIdempotent_iff, isMulIdempotent_iff]; rintro ⟨_, hmul⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X; let p := var x + var y
  have hmem := (mem_mul_union p p {x, y}).mpr ⟨{x}, Or.inl rfl, {y}, Or.inr rfl, rfl⟩
  rw [hmul p] at hmem; rcases hmem with hx | hy
  · exact hxy (Finset.mem_singleton.mp ((mem_var x _).mp hx ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self y))).symm
  · exact hxy (Finset.mem_singleton.mp ((mem_var y _).mp hy ▸ Finset.mem_insert_self x {y}))
private lemma sum_image_idempotent {S : Type s} [AddCommMonoid S] (hadd : IsAddIdempotent S)
    {α β : Type*} [DecidableEq β] (A : Finset α) (g : α → β) (f : β → S) :
    (∑ y ∈ A.image g, f y) = ∑ x ∈ A, f (g x) := by
  classical
  rw [isAddIdempotent_iff] at hadd; induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha, ← ih]; by_cases hg : g a ∈ A.image g
    · rw [Finset.insert_eq_of_mem hg, ← Finset.insert_erase hg,
        Finset.sum_insert (Finset.notMem_erase _ _), ← add_assoc, hadd (f (g a))]
    · rw [Finset.sum_insert hg]
private lemma prod_union_of_isMulIdempotent {S : Type s} [CommMonoid S]
    (hmul : IsMulIdempotent S) [DecidableEq X] (v : X → S) (a b : Finset X) :
    (∏ x ∈ a, v x) * ∏ x ∈ b, v x = ∏ x ∈ a ∪ b, v x := by
  rw [isMulIdempotent_iff] at hmul; induction a using Finset.induction_on with
  | empty => simp
  | insert x a hx ih =>
    rw [Finset.prod_insert hx, mul_assoc, ih, Finset.insert_union]; by_cases hxb : x ∈ a ∪ b
    · rw [Finset.insert_eq_of_mem hxb, ← Finset.insert_erase hxb,
        Finset.prod_insert (Finset.notMem_erase x _), ← mul_assoc, hmul (v x)]
    · rw [Finset.prod_insert hxb]
/-- Universal semiring homomorphism `𝕎[X] →+* S` into any fully idempotent commutative semiring. -/
noncomputable def lift [Fintype X] {S : Type s} [CommSemiring S] (hadd : IsAddIdempotent S)
    (hmul : IsMulIdempotent S) (v : X → S) : WhySemiring X →+* S where
  toFun p := by classical exact ∑ m ∈ p.sets.toFinset, ∏ x ∈ m, v x
  map_zero' := by
    classical
    rw [show (0 : WhySemiring X).sets.toFinset = ∅ by ext; simp]; simp
  map_one' := by
    classical
    rw [show (1 : WhySemiring X).sets.toFinset = {∅} by ext; simp]; simp
  map_add' p q := by
    classical
    have hset : (p + q).sets.toFinset =
        (p.sets.toFinset.disjSum q.sets.toFinset).image (Sum.elim id id) := by
      ext; simp [Finset.mem_disjSum, Sum.exists]
    rw [hset, sum_image_idempotent hadd, Finset.sum_disjSum]; rfl
  map_mul' p q := by
    classical
    have hset : (p * q).sets.toFinset =
        (p.sets.toFinset ×ˢ q.sets.toFinset).image fun ab ↦ ab.1 ∪ ab.2 := by
      ext; simp only [Set.mem_toFinset, mem_mul_union, Finset.mem_image, Finset.mem_product,
        Prod.exists]; aesop
    rw [hset, sum_image_idempotent hadd, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun ab _ ↦ (prod_union_of_isMulIdempotent hmul v ab.1 ab.2).symm
@[simp] theorem lift_var [Fintype X] {S : Type s} [CommSemiring S] (hadd : IsAddIdempotent S)
    (hmul : IsMulIdempotent S) (v : X → S) (x : X) : lift hadd hmul v (var x) = v x := by
  classical
  change (∑ m ∈ (var x).sets.toFinset, ∏ y ∈ m, v y) = v x
  rw [show (var x).sets.toFinset = {{x}} by ext; simp]; simp
end WhySemiring
theorem isAddIdempotent_whySemiring (X : Type u) : IsAddIdempotent (WhySemiring X) :=
  isAddIdempotent_iff.mpr fun _ ↦ WhySemiring.ext (Set.union_self _)

private lemma exists_cover_transfer {X : Type u} [Fintype X] {ι₁ : Type w} {ι₂ : Type w'}
    (f₁ : ι₁ → WhySemiring X) (f₂ : ι₂ → WhySemiring X)
    (hmin : ∀ p : WhySemiring X, min (fiberMult f₁ p) ((max (Fintype.card X) 1 : ℕ) : ℕ∞) =
      min (fiberMult f₂ p) ((max (Fintype.card X) 1 : ℕ) : ℕ∞)) (s : Finset X)
    (h₁ : ∃ g₁ : ι₁ → Finset X, (∀ i, g₁ i ∈ (f₁ i).sets) ∧ (↑s : Set X) = ⋃ i, (↑(g₁ i) : Set X)) :
    ∃ g₂ : ι₂ → Finset X, (∀ j, g₂ j ∈ (f₂ j).sets) ∧ (↑s : Set X) = ⋃ j, (↑(g₂ j) : Set X) := by
  classical
  obtain ⟨g₁, hg₁_mem, hs_eq⟩ := h₁; let N : ℕ∞ := ((max (Fintype.card X) 1 : ℕ) : ℕ∞)
  have hn_pos : (0 : ℕ∞) < N := lt_of_lt_of_le zero_lt_one (Nat.cast_le.mpr (Nat.le_max_right _ _))
  have hne_imp (j : ι₂) : ∃ i : ι₁, f₁ i = f₂ j := by
    rw [← fiberMult_ne_zero_iff]; intro h0; have hm := hmin (f₂ j); rw [h0, zero_min] at hm
    rcases min_choice (fiberMult f₂ (f₂ j)) N with h | h
    · exact (fiberMult_ne_zero_iff f₂ (f₂ j)).mpr ⟨j, rfl⟩ (h ▸ hm.symm)
    · exact hn_pos.ne (h ▸ hm)
  have hsub (i : ι₁) : (↑(g₁ i) : Set X) ⊆ ↑s :=
    hs_eq ▸ Set.subset_iUnion (fun k ↦ (↑(g₁ k) : Set X)) i
  choose g_def hg_def_mem hg_def_sub using fun j : ι₂ ↦ let ⟨i, hi⟩ := hne_imp j
    (⟨g₁ i, hi ▸ hg₁_mem i, hsub i⟩ : ∃ t, t ∈ (f₂ j).sets ∧ (↑t : Set X) ⊆ ↑s)
  choose idx hidx using fun x : s ↦ Set.mem_iUnion.mp (hs_eq ▸ x.2 : x.1 ∈ ⋃ i, (↑(g₁ i) : Set X))
  let I₀ : Finset ι₁ := Finset.univ.image idx
  have hI₀ : I₀.card ≤ Fintype.card X :=
    (Finset.card_image_le (f := idx) (s := Finset.univ)).trans (by simpa using s.card_le_univ)
  obtain ⟨φ, hφ_inj, hφ_val⟩ := exists_fiber_inj f₁ f₂ I₀ fun p ↦
    (hmin p ▸ le_min (card_sub_le_fiberMult f₁ I₀ p) (Nat.cast_le.mpr
      ((Fintype.card_subtype_le _).trans (by simpa using hI₀.trans (Nat.le_max_left _ _))))).trans
      (min_le_left _ _)
  let g₂ (j : ι₂) : Finset X :=
    if hj : ∃ u : I₀, φ u = j then g₁ (Classical.choose hj).1 else g_def j
  refine ⟨g₂, fun j ↦ ?_, Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion_subset fun j ↦ ?_)⟩
  · dsimp only [g₂]; split_ifs with hj
    · have hmem := hg₁_mem (Classical.choose hj).1
      rwa [← hφ_val (Classical.choose hj), Classical.choose_spec hj] at hmem
    · exact hg_def_mem j
  · let u : I₀ := ⟨idx ⟨x, hx⟩, Finset.mem_image_of_mem idx (Finset.mem_univ _)⟩
    refine Set.mem_iUnion.mpr ⟨φ u, ?_⟩; dsimp only [g₂]; split_ifs with hj
    · rw [hφ_inj (Classical.choose_spec hj)]; exact hidx ⟨x, hx⟩
    · exact False.elim (hj ⟨u, rfl⟩)
  · dsimp only [g₂]; split_ifs; exacts [hsub _, hg_def_sub j]
private noncomputable def whyMprod {X : Type u} (μ : WhySemiring X → ℕ∞) : WhySemiring X :=
  ⟨{s : Finset X | ∃ g : MultCarrier μ → Finset X,
    (∀ z, g z ∈ z.1.sets) ∧ (↑s : Set X) = ⋃ z, (↑(g z) : Set X)}⟩
private lemma mem_whyMprod_fiberMult_iff {X : Type u} [Finite X] {ι : Type w}
    (f : ι → WhySemiring X) (s : Finset X) : s ∈ (whyMprod (fiberMult f)).sets ↔
      ∃ g : ι → Finset X, (∀ i, g i ∈ (f i).sets) ∧ (↑s : Set X) = ⋃ i, (↑(g i) : Set X) := by
  let _ := Fintype.ofFinite X; have hμ := fiberMult_multCarrier_fst (fiberMult f)
  exact ⟨exists_cover_transfer _ f (fun p ↦ by rw [hμ]) s,
    exists_cover_transfer f _ (fun p ↦ by rw [hμ]) s⟩
private lemma mem_whyMprod_constMult {X : Type u} (a : WhySemiring X) (k : ℕ∞) (s : Finset X) :
    s ∈ (whyMprod (constMult a k)).sets ↔ ∃ g : {n : ℕ // (n : ℕ∞) < k} → Finset X,
      (∀ n, g n ∈ a.sets) ∧ (↑s : Set X) = ⋃ n, (↑(g n) : Set X) := by
  have hz {b : WhySemiring X} {m : ℕ} (h : (m : ℕ∞) < constMult a k b) : b = a ∧ (m : ℕ∞) < k := by
    by_cases hba : b = a; · subst hba; exact ⟨rfl, by rwa [constMult_self] at h⟩
    · rw [constMult_of_ne k hba] at h; exact False.elim (not_lt_zero h)
  refine ⟨fun ⟨g, hg, hs⟩ ↦ ⟨fun n ↦ g ⟨a, n.1, (constMult_self a k).symm ▸ n.2⟩,
    fun n ↦ hg ⟨a, n.1, (constMult_self a k).symm ▸ n.2⟩, ?_⟩,
    fun ⟨g, hg, hs⟩ ↦ ⟨fun z ↦ g ⟨z.2.1, (hz z.2.2).2⟩,
      fun ⟨_, m, hm⟩ ↦ by obtain ⟨rfl, hm'⟩ := hz hm; exact hg ⟨m, hm'⟩, ?_⟩⟩
  · rw [hs]; ext; simp only [Set.mem_iUnion, Finset.mem_coe]
    exact ⟨fun ⟨⟨_, m, hm⟩, hx⟩ ↦ by obtain ⟨rfl, hm'⟩ := hz hm; exact ⟨⟨m, hm'⟩, hx⟩,
      fun ⟨n, hx⟩ ↦ ⟨⟨a, n.1, (constMult_self a k).symm ▸ n.2⟩, hx⟩⟩
  · rw [hs]; ext; simp only [Set.mem_iUnion, Finset.mem_coe]
    exact ⟨fun ⟨n, hx⟩ ↦ ⟨⟨a, n.1, (constMult_self a k).symm ▸ n.2⟩, hx⟩,
      fun ⟨z, hx⟩ ↦ ⟨⟨z.2.1, (hz z.2.2).2⟩, hx⟩⟩
private lemma whySemiring_finset_prod_sets {X : Type u} {ι : Type*} (A : Finset ι)
    (f : ι → WhySemiring X) (s : Finset X) : s ∈ (∏ i ∈ A, f i).sets ↔ ∃ g : ι → Finset X,
      (∀ i ∈ A, g i ∈ (f i).sets) ∧ (↑s : Set X) = ⋃ i ∈ A, (↑(g i) : Set X) := by
  classical
  induction A using Finset.induction_on generalizing s with
  | empty =>
    simp only [Finset.prod_empty, WhySemiring.mem_one, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, Set.iUnion_false, Set.iUnion_empty, true_and]
    exact ⟨fun hs ↦ ⟨fun _ ↦ ∅, by simp [hs]⟩, fun ⟨_, hs⟩ ↦ Finset.coe_eq_empty.mp hs⟩
  | insert a A ha ih =>
    rw [Finset.prod_insert ha, WhySemiring.mem_mul]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, hs⟩; obtain ⟨g', hg', hv_eq⟩ := (ih v).mp hv
      refine ⟨Function.update g' a u, fun i hi ↦ ?_, ?_⟩
      · simp only [Finset.mem_insert, Function.update_apply] at hi ⊢; aesop
      · rw [hs, hv_eq]; ext; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe,
          Finset.mem_insert, Function.update_apply]; aesop
    · rintro ⟨g, hg, hs⟩; refine ⟨g a, hg a (Finset.mem_insert_self a A), A.biUnion g,
        (ih _).mpr ⟨g, fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), by simp⟩, ?_⟩
      rw [hs]; ext; simp

noncomputable instance instInfinitarySemiringWhySemiring (X : Type u) [Fintype X] :
    InfinitarySemiring (WhySemiring X) where
  msum μ := ⟨⋃ a : {p : WhySemiring X // μ p ≠ 0}, a.1.sets⟩
  mprod μ := ⟨{s : Finset X | ∃ g : MultCarrier μ → Finset X,
    (∀ z, g z ∈ z.1.sets) ∧ (↑s : Set X) = ⋃ z, (↑(g z) : Set X)}⟩
  msum_fin f := by
    exact msum_fin_of_union WhySemiring.sets (fun _ _ ↦ WhySemiring.ext) rfl (fun _ _ ↦ rfl) f _ rfl
  mprod_fin f := by
    ext s; change s ∈ (whyMprod (fiberMult f)).sets ↔ s ∈ (∏ i, f i).sets
    rw [mem_whyMprod_fiberMult_iff, whySemiring_finset_prod_sets]; simp
  msum_const_zero k := by exact WhySemiring.ext (iUnion_constMult_zero WhySemiring.sets rfl k)
  mprod_of_zero_pos μ h0 := by
    ext s; change (∃ g : MultCarrier μ → Finset X, _) ↔ s ∈ (0 : WhySemiring X).sets
    simp only [WhySemiring.notMem_zero, iff_false, not_exists, not_and]
    exact fun g hg _ ↦ hg ⟨0, ⟨0, pos_iff_ne_zero.mpr h0⟩⟩
  msum_add μ₁ μ₂ := by exact WhySemiring.ext (iUnion_add_ne_zero WhySemiring.sets μ₁ μ₂)
  mprod_add μ₁ μ₂ := by
    classical
    ext s; let fsum : MultCarrier μ₁ ⊕ MultCarrier μ₂ → WhySemiring X :=
      Sum.elim Sigma.fst Sigma.fst
    have hμ : μ₁ + μ₂ = fiberMult fsum := by
      rw [fiberMult_sumElim, fiberMult_multCarrier_fst, fiberMult_multCarrier_fst]
    change s ∈ (whyMprod (μ₁ + μ₂)).sets ↔ s ∈ (whyMprod μ₁ * whyMprod μ₂).sets
    rw [hμ, mem_whyMprod_fiberMult_iff, WhySemiring.mem_mul]
    refine ⟨fun ⟨g, hg, hs⟩ ↦ ⟨(⋃ z₁, (↑(g (.inl z₁)) : Set X)).toFinset,
      ⟨fun z₁ ↦ g (.inl z₁), fun z₁ ↦ hg (.inl z₁), Set.coe_toFinset _⟩,
      (⋃ z₂, (↑(g (.inr z₂)) : Set X)).toFinset,
      ⟨fun z₂ ↦ g (.inr z₂), fun z₂ ↦ hg (.inr z₂), Set.coe_toFinset _⟩, ?_⟩,
      fun ⟨a, ⟨g₁, hg₁, ha⟩, b, ⟨g₂, hg₂, hb⟩, hs⟩ ↦
        ⟨Sum.elim g₁ g₂, fun w ↦ by cases w <;> simp [fsum, hg₁, hg₂], ?_⟩⟩
    · rw [hs, Set.coe_toFinset, Set.coe_toFinset]; ext; simp [Sum.exists]
    · rw [hs, ha, hb]; ext; simp [Sum.exists]
  msum_mono_carrier h := by exact msum_mono_of_union WhySemiring.sets h
  mprod_mono_carrier h s hs := by
    obtain ⟨w, hw, hs_eq⟩ := (mem_whyMprod_fiberMult_iff _ s).mp hs
    exact (mem_whyMprod_fiberMult_iff _ s).mpr ⟨w, fun i ↦ h i (hw i), hs_eq⟩
  msum_fiber μ := by
    exact WhySemiring.ext (iUnion_fiberMult_constMult WhySemiring.sets
      (fun ν ↦ ⟨⋃ a : {p : WhySemiring X // ν p ≠ 0}, a.1.sets⟩) (fun _ ↦ rfl) μ)
  mprod_fiber μ := by
    classical
    ext s; let F (a : WhySemiring X) : WhySemiring X := whyMprod (constMult a (μ a))
    change s ∈ (whyMprod μ).sets ↔ s ∈ (whyMprod (fiberMult F)).sets
    rw [mem_whyMprod_fiberMult_iff F]; refine ⟨fun ⟨g, hg, hs⟩ ↦ ?_, fun ⟨t, ht, hs_eq⟩ ↦ ?_⟩
    · refine ⟨fun a ↦ (⋃ n : {n : ℕ // (n : ℕ∞) < μ a}, (↑(g ⟨a, n⟩) : Set X)).toFinset,
        fun a ↦ (mem_whyMprod_constMult a (μ a) _).mpr
          ⟨fun n ↦ g ⟨a, n⟩, fun n ↦ hg ⟨a, n⟩, Set.coe_toFinset _⟩, ?_⟩
      rw [hs]; ext; simp [Sigma.exists]
    · choose ga hga hga_eq using fun a ↦ (mem_whyMprod_constMult a (μ a) (t a)).mp (ht a)
      refine ⟨fun z ↦ ga z.1 z.2, fun z ↦ hga z.1 z.2, ?_⟩
      rw [hs_eq]; ext; simp only [Set.mem_iUnion, hga_eq, Sigma.exists]

@[simp] theorem mem_isum_whySemiring {X : Type u} [Fintype X] {ι : Type w}
    (f : ι → WhySemiring X) (s : Finset X) : s ∈ (isum f).sets ↔ ∃ i, s ∈ (f i).sets := by
  rw [isum_def]; exact mem_iUnion_fiberMult WhySemiring.sets f s
theorem mem_iprod_whySemiring {X : Type u} [Fintype X] {ι : Type w} (f : ι → WhySemiring X)
    (s : Finset X) : s ∈ (iprod f).sets ↔
      ∃ g : ι → Finset X, (∀ i, g i ∈ (f i).sets) ∧ (↑s : Set X) = ⋃ i, (↑(g i) : Set X) := by
  rw [iprod_def]; exact mem_whyMprod_fiberMult_iff f s
theorem isInfNIdempotent_whySemiring (X : Type u) [Fintype X] :
    IsInfNIdempotent (WhySemiring X) (max (Fintype.card X) 1) := by
  rw [isInfNIdempotent_def]; intro a k l hk hl
  let N : ℕ∞ := ((max (Fintype.card X) 1 : ℕ) : ℕ∞)
  have h1 : (0 : ℕ∞) < N := lt_of_lt_of_le zero_lt_one (Nat.cast_le.mpr (Nat.le_max_right _ _))
  have hmin (p : WhySemiring X) :
      min (fiberMult (Sigma.fst : MultCarrier (constMult a k) → WhySemiring X) p) N =
      min (fiberMult (Sigma.fst : MultCarrier (constMult a l) → WhySemiring X) p) N := by
    rw [fiberMult_multCarrier_fst, fiberMult_multCarrier_fst]; by_cases hp : p = a
    · subst hp; rw [constMult_self, constMult_self, min_eq_right hk, min_eq_right hl]
    · rw [constMult_of_ne k hp, constMult_of_ne l hp]
  refine ⟨WhySemiring.ext ?_, WhySemiring.ext <| Set.ext fun s ↦
    ⟨exists_cover_transfer _ _ hmin s, exists_cover_transfer _ _ (fun p ↦ (hmin p).symm) s⟩⟩
  change (⋃ b : {p // constMult a k p ≠ 0}, b.1.sets) = ⋃ b : {p // constMult a l p ≠ 0}, b.1.sets
  rw [iUnion_constMult_of_ne_zero WhySemiring.sets a (ne_of_gt (h1.trans_le hk)),
    iUnion_constMult_of_ne_zero WhySemiring.sets a (ne_of_gt (h1.trans_le hl))]
theorem isInfNIdempotent_card_whySemiring (X : Type u) [Fintype X] [Nonempty X] :
    IsInfNIdempotent (WhySemiring X) (Fintype.card X) := by
  simpa [Nat.max_eq_left Fintype.card_pos] using isInfNIdempotent_whySemiring X

/-! ### Positive Boolean semiring `PosBool[X]` and finitary absorptive semiring `𝕊[X]` -/
/-- The free lattice provenance semiring `PosBool[X]` of upward-closed families of finite sets. -/
@[ext] structure PosBoolSemiring (X : Type u) where
  /-- Upward-closed family of finite subsets of `X`. -/
  carrier : Set (Finset X)
  /-- Upward closure with respect to subset inclusion. -/
  upper' : IsUpperSet carrier
namespace PosBoolSemiring
variable {X : Type u}
instance instZero : Zero (PosBoolSemiring X) := ⟨⟨∅, isUpperSet_empty⟩⟩
instance instOne : One (PosBoolSemiring X) := ⟨⟨Set.univ, isUpperSet_univ⟩⟩
instance instAdd : Add (PosBoolSemiring X) :=
  ⟨fun p q ↦ ⟨p.carrier ∪ q.carrier, p.upper'.union q.upper'⟩⟩
instance instMul : Mul (PosBoolSemiring X) :=
  ⟨fun p q ↦ ⟨p.carrier ∩ q.carrier, p.upper'.inter q.upper'⟩⟩
/-- Indeterminate generator `{s | x ∈ s}` in `PosBool[X]`. -/
def var (x : X) : PosBoolSemiring X := ⟨{s | x ∈ s}, fun _ _ h hx ↦ h hx⟩
@[simp] theorem notMem_zero (s : Finset X) : s ∉ (0 : PosBoolSemiring X).carrier :=
  Set.notMem_empty s
@[simp] theorem mem_one (s : Finset X) : s ∈ (1 : PosBoolSemiring X).carrier := trivial
@[simp] theorem mem_add (p q : PosBoolSemiring X) (s : Finset X) :
    s ∈ (p + q).carrier ↔ s ∈ p.carrier ∨ s ∈ q.carrier := Set.mem_union s p.carrier q.carrier
@[simp] theorem mem_mul (p q : PosBoolSemiring X) (s : Finset X) :
    s ∈ (p * q).carrier ↔ s ∈ p.carrier ∧ s ∈ q.carrier := Set.mem_inter_iff s p.carrier q.carrier
@[simp] theorem mem_var (x : X) (s : Finset X) : s ∈ (var x).carrier ↔ x ∈ s := by rfl
instance instCommSemiring : CommSemiring (PosBoolSemiring X) where
  add_assoc _ _ _ := (by ext; simp [or_assoc]); add_comm _ _ := (by ext; simp [or_comm])
  zero_add _ := (by ext; simp); add_zero _ := (by ext; simp); nsmul := nsmulRec; npow := npowRec
  mul_assoc _ _ _ := (by ext; simp [and_assoc]); mul_comm _ _ := (by ext; simp [and_comm])
  one_mul _ := (by ext; simp); mul_one _ := (by ext; simp)
  zero_mul _ := (by ext; simp); mul_zero _ := (by ext; simp)
  left_distrib _ _ _ := (by ext; simp; tauto); right_distrib _ _ _ := (by ext; simp; tauto)
instance instPartialOrder : PartialOrder (PosBoolSemiring X) :=
  PartialOrder.lift carrier fun _ _ ↦ PosBoolSemiring.ext
@[simp] theorem le_iff {p q : PosBoolSemiring X} : p ≤ q ↔ p.carrier ⊆ q.carrier := by rfl
instance instCanonicallyOrderedAdd : CanonicallyOrderedAdd (PosBoolSemiring X) := by
  exact canonicallyOrdered_of_union carrier (fun _ _ ↦ PosBoolSemiring.ext) (fun _ _ ↦ rfl) le_iff
instance instNontrivial : Nontrivial (PosBoolSemiring X) := by
  exact nontrivial_of_mem_one carrier rfl ∅ trivial
noncomputable instance instInfinitarySemiring : InfinitarySemiring (PosBoolSemiring X) where
  msum μ := ⟨⋃ a : {p : PosBoolSemiring X // μ p ≠ 0}, a.1.carrier,
    isUpperSet_iUnion fun a ↦ a.1.upper'⟩
  mprod μ := ⟨⋂ a : {p : PosBoolSemiring X // μ p ≠ 0}, a.1.carrier,
    isUpperSet_iInter fun a ↦ a.1.upper'⟩
  msum_fin f := by
    exact msum_fin_of_union carrier (fun _ _ ↦ PosBoolSemiring.ext) rfl (fun _ _ ↦ rfl) f _ rfl
  mprod_fin f := by
    ext s; have hp (A : Finset (Fin _)) : s ∈ (∏ i ∈ A, f i).carrier ↔ ∀ i ∈ A, s ∈ (f i).carrier :=
      Finset.induction_on A (by simp) fun a A ha ih ↦ by simp [Finset.prod_insert ha, ih]
    rw [hp]; simp [fiberMult_ne_zero_iff]
  msum_const_zero k := by exact PosBoolSemiring.ext (iUnion_constMult_zero carrier rfl k)
  mprod_of_zero_pos μ h0 := by
    ext s; change s ∈ (⋂ a : {p : PosBoolSemiring X // μ p ≠ 0}, a.1.carrier) ↔ _
    simp only [Set.mem_iInter, Subtype.forall, notMem_zero, iff_false, not_forall]
    exact ⟨0, h0, notMem_zero s⟩
  msum_add μ₁ μ₂ := by exact PosBoolSemiring.ext (iUnion_add_ne_zero carrier μ₁ μ₂)
  mprod_add μ₁ μ₂ := by
    ext s; rw [mem_mul]
    simp only [Set.mem_iInter, Subtype.forall, Pi.add_apply, ne_eq, add_eq_zero, not_and_or]; aesop
  msum_mono_carrier h := by exact msum_mono_of_union carrier h
  mprod_mono_carrier h s hs := by
    simp only [Set.mem_iInter, Subtype.forall, fiberMult_ne_zero_iff] at hs ⊢
    rintro _ ⟨i, rfl⟩; exact h i (hs _ ⟨i, rfl⟩)
  msum_fiber μ := by
    exact PosBoolSemiring.ext (iUnion_fiberMult_constMult carrier
      (fun ν ↦ ⟨⋃ a : {p : PosBoolSemiring X // ν p ≠ 0}, a.1.carrier,
        isUpperSet_iUnion fun b ↦ b.1.upper'⟩) (fun _ ↦ rfl) μ)
  mprod_fiber μ := by
    ext s; simp only [Set.mem_iInter, Subtype.forall, fiberMult_ne_zero_iff, forall_exists_index,
      forall_apply_eq_imp_iff, constMult_def, ne_eq, ite_eq_right_iff, Classical.not_imp]
    exact ⟨fun h a _ ⟨rfl, hb⟩ ↦ h _ hb, fun h p hp ↦ h p p ⟨rfl, hp⟩⟩
end PosBoolSemiring
theorem isLatticeSemiring_posBoolSemiring (X : Type u) : IsLatticeSemiring (PosBoolSemiring X) := by
  rw [isLatticeSemiring_iff, isFullyIdempotent_iff, isAddIdempotent_iff, isMulIdempotent_iff,
    isAbsorptive_iff]
  exact ⟨⟨fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩, fun _ _ ↦ by ext; simp; tauto⟩
@[simp] theorem mem_isum_posBoolSemiring {X : Type u} {ι : Type w} (f : ι → PosBoolSemiring X)
    (s : Finset X) : s ∈ (isum f).carrier ↔ ∃ i, s ∈ (f i).carrier := by
  rw [isum_def]; exact mem_iUnion_fiberMult PosBoolSemiring.carrier f s
@[simp] theorem mem_iprod_posBoolSemiring {X : Type u} {ι : Type w} (f : ι → PosBoolSemiring X)
    (s : Finset X) : s ∈ (iprod f).carrier ↔ ∀ i, s ∈ (f i).carrier := by
  rw [iprod_def]; change s ∈ (⋂ a : {p : PosBoolSemiring X // fiberMult f p ≠ 0}, a.1.carrier) ↔ _
  simp [fiberMult_ne_zero_iff]

/-- The finitary absorptive polynomial provenance semiring `𝕊[X]` of upward-closed sets in
`X → ℕ`. -/
@[ext] structure SorbSemiring (X : Type u) where
  /-- Upward-closed set of exponent profiles `X → ℕ`. -/
  carrier : Set (X → ℕ)
  /-- Upward closure with respect to coordinatewise `≤`. -/
  upper' : IsUpperSet carrier
namespace SorbSemiring
variable {X : Type u}
instance instZero : Zero (SorbSemiring X) := ⟨⟨∅, isUpperSet_empty⟩⟩
instance instOne : One (SorbSemiring X) := ⟨⟨Set.univ, isUpperSet_univ⟩⟩
instance instAdd : Add (SorbSemiring X) :=
  ⟨fun p q ↦ ⟨p.carrier ∪ q.carrier, p.upper'.union q.upper'⟩⟩
instance instMul : Mul (SorbSemiring X) :=
  ⟨fun p q ↦ ⟨{u | ∃ m₁ ∈ p.carrier, ∃ m₂ ∈ q.carrier, m₁ + m₂ ≤ u},
    fun _ _ huv ⟨m₁, hm₁, m₂, hm₂, hle⟩ ↦ ⟨m₁, hm₁, m₂, hm₂, hle.trans huv⟩⟩⟩
/-- Principal monomial upper set `{u | m ≤ u}` in `𝕊[X]`. -/
def monom (m : X → ℕ) : SorbSemiring X := ⟨{u | m ≤ u}, fun _ _ huv hmu ↦ hmu.trans huv⟩
@[simp] theorem notMem_zero (u : X → ℕ) : u ∉ (0 : SorbSemiring X).carrier := Set.notMem_empty u
@[simp] theorem mem_one (u : X → ℕ) : u ∈ (1 : SorbSemiring X).carrier := trivial
@[simp] theorem mem_add (p q : SorbSemiring X) (u : X → ℕ) :
    u ∈ (p + q).carrier ↔ u ∈ p.carrier ∨ u ∈ q.carrier := Set.mem_union u p.carrier q.carrier
@[simp] theorem mem_mul (p q : SorbSemiring X) (u : X → ℕ) :
    u ∈ (p * q).carrier ↔ ∃ m₁ ∈ p.carrier, ∃ m₂ ∈ q.carrier, m₁ + m₂ ≤ u := by rfl
@[simp] theorem mem_monom (m u : X → ℕ) : u ∈ (monom m).carrier ↔ m ≤ u := by rfl
instance instCommSemiring : CommSemiring (SorbSemiring X) where
  add_assoc _ _ _ := (by ext; simp [or_assoc]); add_comm _ _ := (by ext; simp [or_comm])
  zero_add _ := (by ext; simp); add_zero _ := (by ext; simp); nsmul := nsmulRec; npow := npowRec
  mul_assoc a b c := by exact SorbSemiring.ext (absorptiveMul_assoc a.carrier b.carrier c.carrier)
  one_mul a := (by exact SorbSemiring.ext (univ_absorptiveMul a.upper'))
  mul_one a := (by exact SorbSemiring.ext (absorptiveMul_univ a.upper'))
  zero_mul _ := (by ext; simp); mul_zero _ := (by ext; simp)
  left_distrib _ _ _ := (by ext; simp; aesop); right_distrib _ _ _ := (by ext; simp; aesop)
  mul_comm a b := by exact SorbSemiring.ext (absorptiveMul_comm a.carrier b.carrier)
instance instPartialOrder : PartialOrder (SorbSemiring X) :=
  PartialOrder.lift carrier fun _ _ ↦ SorbSemiring.ext
@[simp] theorem le_iff {p q : SorbSemiring X} : p ≤ q ↔ p.carrier ⊆ q.carrier := by rfl
instance instCanonicallyOrderedAdd : CanonicallyOrderedAdd (SorbSemiring X) := by
  exact canonicallyOrdered_of_union carrier (fun _ _ ↦ SorbSemiring.ext) (fun _ _ ↦ rfl) le_iff
instance instNontrivial : Nontrivial (SorbSemiring X) := by
  exact nontrivial_of_mem_one carrier rfl 0 trivial
end SorbSemiring
theorem isAbsorptive_sorbSemiring (X : Type u) : IsAbsorptive (SorbSemiring X) :=
  isAbsorptive_iff.mpr fun a b ↦ SorbSemiring.ext (absorptive_union_self a.upper' b.carrier)

/-! ### Infinitary absorptive polynomial provenance semiring `𝕊^∞[X]` -/
/-- The infinitary absorptive polynomial semiring `𝕊^∞[X]` of upward-closed sets in `X → ℕ∞`. -/
@[ext] structure SorbInfSemiring (X : Type u) where
  /-- Upward-closed set of extended-natural exponent profiles `X → ℕ∞`. -/
  carrier : Set (X → ℕ∞)
  /-- Upward closure with respect to coordinatewise `≤`. -/
  upper' : IsUpperSet carrier
namespace SorbInfSemiring
variable {X : Type u}
instance instZero : Zero (SorbInfSemiring X) := ⟨⟨∅, isUpperSet_empty⟩⟩
instance instOne : One (SorbInfSemiring X) := ⟨⟨Set.univ, isUpperSet_univ⟩⟩
instance instAdd : Add (SorbInfSemiring X) :=
  ⟨fun p q ↦ ⟨p.carrier ∪ q.carrier, p.upper'.union q.upper'⟩⟩
instance instMul : Mul (SorbInfSemiring X) :=
  ⟨fun p q ↦ ⟨{u | ∃ m₁ ∈ p.carrier, ∃ m₂ ∈ q.carrier, m₁ + m₂ ≤ u},
    fun _ _ huv ⟨m₁, hm₁, m₂, hm₂, hle⟩ ↦ ⟨m₁, hm₁, m₂, hm₂, hle.trans huv⟩⟩⟩
/-- Principal monomial upper set `{u | m ≤ u}` in `𝕊^∞[X]`. -/
def monom (m : X → ℕ∞) : SorbInfSemiring X := ⟨{u | m ≤ u}, fun _ _ huv hmu ↦ hmu.trans huv⟩
@[simp] theorem notMem_zero (u : X → ℕ∞) : u ∉ (0 : SorbInfSemiring X).carrier := Set.notMem_empty u
@[simp] theorem mem_one (u : X → ℕ∞) : u ∈ (1 : SorbInfSemiring X).carrier := trivial
@[simp] theorem mem_add (p q : SorbInfSemiring X) (u : X → ℕ∞) :
    u ∈ (p + q).carrier ↔ u ∈ p.carrier ∨ u ∈ q.carrier := Set.mem_union u p.carrier q.carrier
@[simp] theorem mem_mul (p q : SorbInfSemiring X) (u : X → ℕ∞) :
    u ∈ (p * q).carrier ↔ ∃ m₁ ∈ p.carrier, ∃ m₂ ∈ q.carrier, m₁ + m₂ ≤ u := by rfl
@[simp] theorem mem_monom (m u : X → ℕ∞) : u ∈ (monom m).carrier ↔ m ≤ u := by rfl
instance instCommSemiring : CommSemiring (SorbInfSemiring X) where
  add_assoc _ _ _ := (by ext; simp [or_assoc]); add_comm _ _ := (by ext; simp [or_comm])
  zero_add _ := (by ext; simp); add_zero _ := (by ext; simp); nsmul := nsmulRec; npow := npowRec
  mul_assoc a b c := by
    exact SorbInfSemiring.ext (absorptiveMul_assoc a.carrier b.carrier c.carrier)
  one_mul a := (by exact SorbInfSemiring.ext (univ_absorptiveMul a.upper'))
  mul_one a := (by exact SorbInfSemiring.ext (absorptiveMul_univ a.upper'))
  zero_mul _ := (by ext; simp); mul_zero _ := (by ext; simp)
  left_distrib _ _ _ := (by ext; simp; aesop); right_distrib _ _ _ := (by ext; simp; aesop)
  mul_comm a b := by exact SorbInfSemiring.ext (absorptiveMul_comm a.carrier b.carrier)
instance instPartialOrder : PartialOrder (SorbInfSemiring X) :=
  PartialOrder.lift carrier fun _ _ ↦ SorbInfSemiring.ext
@[simp] theorem le_iff {p q : SorbInfSemiring X} : p ≤ q ↔ p.carrier ⊆ q.carrier := by rfl
instance instCanonicallyOrderedAdd : CanonicallyOrderedAdd (SorbInfSemiring X) := by
  exact canonicallyOrdered_of_union carrier (fun _ _ ↦ SorbInfSemiring.ext) (fun _ _ ↦ rfl) le_iff
instance instNontrivial : Nontrivial (SorbInfSemiring X) := by
  exact nontrivial_of_mem_one carrier rfl 0 trivial
end SorbInfSemiring
theorem isAbsorptive_sorbInfSemiring (X : Type u) : IsAbsorptive (SorbInfSemiring X) :=
  isAbsorptive_iff.mpr fun a b ↦ SorbInfSemiring.ext (absorptive_union_self a.upper' b.carrier)
/-- Infinitary sum in `ℕ∞` defined as the supremum of finite partial sums. -/
noncomputable def enatCoordSum {ι : Type w} (g : ι → ℕ∞) : ℕ∞ := ⨆ s : Finset ι, ∑ i ∈ s, g i
theorem enatCoordSum_def {ι : Type w} (g : ι → ℕ∞) :
    enatCoordSum g = ⨆ s : Finset ι, ∑ i ∈ s, g i := by rfl

private lemma isClosed_of_isUpperSet_enatPi {X : Type u} [Finite X] {U : Set (X → ℕ∞)}
    (hU : IsUpperSet U) : IsClosed U := by
  let M : Set (X → ℕ∞) := {w ∈ U | ∀ v ∈ U, v ≤ w → w ≤ v}
  have hfin := ((wellQuasiOrderedLE_iff (α := X → ℕ∞)).mp inferInstance).2 M
    fun w₁ hw₁ w₂ hw₂ hne hle ↦ hne (le_antisymm hle (hw₂.2 w₁ hw₁.1 hle))
  have hwf : WellFounded ((· < ·) : (X → ℕ∞) → (X → ℕ∞) → Prop) := wellFounded_lt
  have hU_eq : U = ⋃ w ∈ M, Set.Ici w := Set.Subset.antisymm
    (fun u hu ↦ by
      obtain ⟨w, hwS, hwmin⟩ := hwf.has_min {v : X → ℕ∞ | v ∈ U ∧ v ≤ u} ⟨u, hu, le_rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨w, ⟨hwS.1, fun v hvU hvw ↦ ?_⟩, hwS.2⟩
      by_contra hv; exact hwmin v ⟨hvU, hvw.trans hwS.2⟩ (lt_of_le_not_ge hvw hv))
    (fun _ hu ↦ let ⟨_, hwM, hwu⟩ := Set.mem_iUnion₂.mp hu; hU hwu hwM.1)
  rw [hU_eq]; refine hfin.isClosed_biUnion fun w _ ↦ ?_
  rw [show (Set.Ici w : Set (X → ℕ∞)) = ⋂ x : X, (fun u : X → ℕ∞ ↦ u x) ⁻¹' Set.Ici (w x) by
    ext; simp [Pi.le_def]]
  exact isClosed_iInter fun x ↦ isClosed_Ici.preimage (continuous_apply x)
private lemma sorbInf_finset_prod_carrier {X : Type u} {ι : Type*} (A : Finset ι)
    (f : ι → SorbInfSemiring X) (u : X → ℕ∞) : u ∈ (∏ i ∈ A, f i).carrier ↔
      ∃ m : ι → X → ℕ∞, (∀ i ∈ A, m i ∈ (f i).carrier) ∧ (∑ i ∈ A, m i) ≤ u := by
  classical
  induction A using Finset.induction_on generalizing u with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.prod_insert ha, SorbInfSemiring.mem_mul]; refine ⟨?_, ?_⟩
    · rintro ⟨m₁, hm₁, m₂, hm₂, hle⟩; obtain ⟨m', hm', hm'_le⟩ := (ih m₂).mp hm₂
      refine ⟨Function.update m' a m₁, fun i hi ↦ ?_, ?_⟩
      · simp only [Finset.mem_insert, Function.update_apply] at hi ⊢; aesop
      · rw [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl fun i hiA ↦
          Function.update_of_ne (ne_of_mem_of_not_mem hiA ha) m₁ m']
        exact (add_le_add le_rfl hm'_le).trans hle
    · rintro ⟨m, hm, hle⟩; exact ⟨m a, hm a (Finset.mem_insert_self a A), ∑ i ∈ A, m i,
        (ih _).mpr ⟨m, fun i hi ↦ hm i (Finset.mem_insert_of_mem hi), le_rfl⟩,
        by rwa [← Finset.sum_insert ha]⟩
private lemma forall_finset_prod_iff_exists_coordSum {X : Type u} [Finite X] {ι : Type w}
    (f : ι → SorbInfSemiring X) (u : X → ℕ∞) : (∀ s : Finset ι, u ∈ (∏ i ∈ s, f i).carrier) ↔
      ∃ m : ι → X → ℕ∞, (∀ i : ι, m i ∈ (f i).carrier) ∧
        (fun x ↦ enatCoordSum fun i ↦ m i x) ≤ u := by
  refine ⟨fun hall ↦ ?_, fun ⟨m, hm_mem, hm_le⟩ s ↦
    (sorbInf_finset_prod_carrier s f u).mpr ⟨m, fun i _ ↦ hm_mem i, fun x ↦ by
      rw [Finset.sum_apply]; exact (le_iSup (fun s' : Finset ι ↦ ∑ i ∈ s', m i x) s).trans
        (hm_le x)⟩⟩
  classical
  let T : ι ⊕ (Finset ι × X) → Set (ι → X → ℕ∞)
    | .inl i => {m | m i ∈ (f i).carrier} | .inr (s, x) => {m | (∑ i ∈ s, m i x) ≤ u x}
  have hT_closed (γ : ι ⊕ (Finset ι × X)) : IsClosed (T γ) := by
    rcases γ with i | ⟨s, x⟩
    · exact (isClosed_of_isUpperSet_enatPi (f i).upper').preimage (continuous_apply i)
    · have hix (j : ι) : Continuous (fun m : ι → X → ℕ∞ ↦ m j x) :=
        (continuous_apply x).comp (continuous_apply j)
      have hcont : Continuous (fun m : ι → X → ℕ∞ ↦ ∑ i ∈ s, m i x) := by
        induction s using Finset.induction_on with
        | empty => exact continuous_const
        | insert i s hi ih =>
          rw [show (fun m : ι → X → ℕ∞ ↦ ∑ j ∈ insert i s, m j x) =
            fun m ↦ m i x + ∑ j ∈ s, m j x from funext fun _ ↦ Finset.sum_insert hi]
          exact (hix i).add ih
      exact isClosed_Iic.preimage hcont
  by_contra hnot
  have hdisj : Disjoint (Set.univ : Set (ι → X → ℕ∞)) (⋂ γ, T γ) := by
    rw [Set.disjoint_iff]; rintro m ⟨_, hm⟩; apply hnot
    refine ⟨m, fun i ↦ Set.mem_iInter.mp hm (.inl i), fun x ↦ ?_⟩
    dsimp only; rw [enatCoordSum_def, iSup_le_iff]; exact fun s ↦ Set.mem_iInter.mp hm (.inr (s, x))
  obtain ⟨F, hF_disj⟩ := isCompact_univ.elim_finite_subfamily_closed T hT_closed hdisj
  let S : Finset ι := F.biUnion fun | .inl i => {i} | .inr (s, _) => s
  obtain ⟨m₀, hm₀_mem, hm₀_le⟩ := (sorbInf_finset_prod_carrier S f u).mp (hall S)
  have hm₀F : m₀ ∈ (Set.univ : Set (ι → X → ℕ∞)) ∩ ⋂ γ ∈ F, T γ := by
    refine ⟨trivial, Set.mem_iInter₂.mpr fun γ hγ ↦ ?_⟩; rcases γ with i | ⟨s, x⟩
    · exact hm₀_mem i (Finset.mem_biUnion.mpr ⟨.inl i, hγ, Finset.mem_singleton_self i⟩)
    · have hsS : s ⊆ S := fun i hi ↦ Finset.mem_biUnion.mpr ⟨.inr (s, x), hγ, hi⟩
      exact (Finset.sum_le_sum_of_subset hsS).trans
        ((Finset.sum_apply x S m₀).symm.trans_le (hm₀_le x))
  exact Set.disjoint_iff.mp hF_disj hm₀F
private lemma enatCoordSum_sum {α β : Type*} (g : α ⊕ β → ℕ∞) :
    enatCoordSum g = (enatCoordSum fun a ↦ g (.inl a)) + enatCoordSum fun b ↦ g (.inr b) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [enatCoordSum_def, iSup_le_iff]; intro s
    rw [← Finset.toLeft_disjSum_toRight (u := s), Finset.sum_disjSum]
    exact add_le_add (le_iSup (fun s₁ : Finset α ↦ ∑ a ∈ s₁, g (.inl a)) s.toLeft)
      (le_iSup (fun s₂ : Finset β ↦ ∑ b ∈ s₂, g (.inr b)) s.toRight)
  · rw [enatCoordSum_def, enatCoordSum_def, ENat.iSup_add]; refine iSup_le fun s₁ ↦ ?_
    rw [ENat.add_iSup]; refine iSup_le fun s₂ ↦ ?_; rw [← Finset.sum_disjSum s₁ s₂ g]
    exact le_iSup (fun s : Finset (α ⊕ β) ↦ ∑ w ∈ s, g w) (s₁.disjSum s₂)

private noncomputable def sorbMprod {X : Type u} (μ : SorbInfSemiring X → ℕ∞) : SorbInfSemiring X :=
  ⟨{u : X → ℕ∞ | ∃ m : MultCarrier μ → X → ℕ∞,
    (∀ z, m z ∈ z.1.carrier) ∧ (fun x ↦ enatCoordSum fun z ↦ m z x) ≤ u},
    fun _ _ huv ⟨m, hm, hle⟩ ↦ ⟨m, hm, hle.trans huv⟩⟩
private lemma mem_sorbMprod_iff {X : Type u} [Finite X] (μ : SorbInfSemiring X → ℕ∞) (u : X → ℕ∞) :
    u ∈ (sorbMprod μ).carrier ↔ ∀ t : Finset (MultCarrier μ), u ∈ (∏ z ∈ t, z.1).carrier :=
  (forall_finset_prod_iff_exists_coordSum Sigma.fst u).symm
private lemma mem_sorbMprod_fiberMult_iff {X : Type u} [Finite X] {ι : Type w}
    (f : ι → SorbInfSemiring X) (u : X → ℕ∞) :
    u ∈ (sorbMprod (fiberMult f)).carrier ↔ ∀ s : Finset ι, u ∈ (∏ i ∈ s, f i).carrier := by
  rw [mem_sorbMprod_iff]; have hμ := fiberMult_multCarrier_fst (fiberMult f)
  exact ⟨fun ht s ↦ let ⟨t, hp⟩ := exists_finset_prod_eq_of_fiberMult_eq f _ hμ.symm s; hp ▸ ht t,
    fun hs t ↦ let ⟨s, hp⟩ := exists_finset_prod_eq_of_fiberMult_eq _ f hμ t; hp ▸ hs s⟩
private lemma prod_multCarrier_eq_of_le_on {X : Type u} {μ ν : SorbInfSemiring X → ℕ∞}
    (t : Finset (MultCarrier μ)) (h : ∀ z ∈ t, μ z.1 ≤ ν z.1) :
    ∃ s : Finset (MultCarrier ν), (∏ w ∈ s, w.1) = ∏ z ∈ t, z.1 := by
  let emb : {z // z ∈ t} ↪ MultCarrier ν :=
    ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, ⟨z.2.1, lt_of_lt_of_le z.2.2 (h z hz)⟩⟩,
      fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ heq ↦ by
        obtain ⟨rfl, hn⟩ := Sigma.mk.inj_iff.mp heq
        obtain rfl := congrArg Subtype.val (eq_of_heq hn); rfl⟩
  exact ⟨t.attach.map emb, (Finset.prod_map t.attach emb Sigma.fst).trans
    (Finset.prod_attach t Sigma.fst)⟩
private lemma sorbMprod_add {X : Type u} [Finite X] (μ₁ μ₂ : SorbInfSemiring X → ℕ∞) :
    sorbMprod (μ₁ + μ₂) = sorbMprod μ₁ * sorbMprod μ₂ := by
  ext u
  let fsum : MultCarrier μ₁ ⊕ MultCarrier μ₂ → SorbInfSemiring X := Sum.elim Sigma.fst Sigma.fst
  have hμ : μ₁ + μ₂ = fiberMult fsum := by
    rw [fiberMult_sumElim, fiberMult_multCarrier_fst, fiberMult_multCarrier_fst]
  rw [hμ, mem_sorbMprod_fiberMult_iff, forall_finset_prod_iff_exists_coordSum,
    SorbInfSemiring.mem_mul]
  refine ⟨fun ⟨m, hm, hle⟩ ↦ ⟨fun x ↦ enatCoordSum fun z₁ ↦ m (.inl z₁) x,
    ⟨fun z₁ ↦ m (.inl z₁), fun z₁ ↦ hm (.inl z₁), le_rfl⟩,
    fun x ↦ enatCoordSum fun z₂ ↦ m (.inr z₂) x,
    ⟨fun z₂ ↦ m (.inr z₂), fun z₂ ↦ hm (.inr z₂), le_rfl⟩, fun x ↦ ?_⟩,
    fun ⟨u₁, ⟨m₁, hm₁, hle₁⟩, u₂, ⟨m₂, hm₂, hle₂⟩, hle⟩ ↦
      ⟨Sum.elim m₁ m₂, fun w ↦ by cases w <;> simp [fsum, hm₁, hm₂], fun x ↦ ?_⟩⟩
  · dsimp only [Pi.add_apply]; rw [← enatCoordSum_sum (fun w ↦ m w x)]; exact hle x
  · dsimp only; rw [enatCoordSum_sum]; exact (add_le_add (hle₁ x) (hle₂ x)).trans (hle x)
private lemma sorbMprod_finset_sum {X : Type u} [Finite X] {α : Type*} (A : Finset α)
    (ν : α → SorbInfSemiring X → ℕ∞) : sorbMprod (∑ a ∈ A, ν a) = ∏ a ∈ A, sorbMprod (ν a) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    ext u; rw [Finset.sum_empty, mem_sorbMprod_iff]
    simp only [Finset.prod_empty, SorbInfSemiring.mem_one, iff_true]; intro t
    exact Finset.induction_on t (by simp) fun z _ _ _ ↦ False.elim (not_lt_zero z.2.2)
  | insert a A ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sorbMprod_add, ih]

noncomputable instance instInfinitarySemiringSorbInfSemiring (X : Type u) [Fintype X] :
    InfinitarySemiring (SorbInfSemiring X) where
  msum μ := ⟨⋃ a : {p : SorbInfSemiring X // μ p ≠ 0}, a.1.carrier,
    isUpperSet_iUnion fun a ↦ a.1.upper'⟩
  mprod μ := ⟨{u : X → ℕ∞ | ∃ m : MultCarrier μ → (X → ℕ∞),
    (∀ z, m z ∈ z.1.carrier) ∧ (fun x ↦ enatCoordSum fun z ↦ m z x) ≤ u},
    fun _ _ huv ⟨m, hm, hle⟩ ↦ ⟨m, hm, hle.trans huv⟩⟩
  msum_fin f := by
    exact msum_fin_of_union SorbInfSemiring.carrier (fun _ _ ↦ SorbInfSemiring.ext) rfl
      (fun _ _ ↦ rfl) f _ rfl
  mprod_fin f := by
    ext u; change u ∈ (sorbMprod (fiberMult f)).carrier ↔ u ∈ (∏ i, f i).carrier
    rw [mem_sorbMprod_fiberMult_iff]; refine ⟨fun hs ↦ hs Finset.univ, fun hu s ↦ ?_⟩; classical
    have huniv : (∏ i, f i) = (∏ i ∈ s, f i) * ∏ i ∈ Finset.univ \ s, f i := by
      rw [← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ s)]
    exact (isAbsorptive_iff_mul_le.mp (isAbsorptive_sorbInfSemiring X)) _ _ (huniv ▸ hu)
  msum_const_zero k := by
    exact SorbInfSemiring.ext (iUnion_constMult_zero SorbInfSemiring.carrier rfl k)
  mprod_of_zero_pos μ h0 := by
    ext u; change (∃ m : MultCarrier μ → X → ℕ∞, _) ↔ u ∈ (0 : SorbInfSemiring X).carrier
    simp only [SorbInfSemiring.notMem_zero, iff_false, not_exists, not_and]
    exact fun m hm _ ↦ hm ⟨0, ⟨0, pos_iff_ne_zero.mpr h0⟩⟩
  msum_add μ₁ μ₂ := by exact SorbInfSemiring.ext (iUnion_add_ne_zero SorbInfSemiring.carrier μ₁ μ₂)
  mprod_add μ₁ μ₂ := by exact sorbMprod_add μ₁ μ₂
  msum_mono_carrier h := by exact msum_mono_of_union SorbInfSemiring.carrier h
  mprod_mono_carrier h u hu := by
    obtain ⟨m, hm, hle⟩ := ((mem_sorbMprod_fiberMult_iff _ u).trans
      (forall_finset_prod_iff_exists_coordSum _ u)).mp hu
    exact ((mem_sorbMprod_fiberMult_iff _ u).trans
      (forall_finset_prod_iff_exists_coordSum _ u)).mpr ⟨m, fun i ↦ h i (hm i), hle⟩
  msum_fiber μ := by
    exact SorbInfSemiring.ext (iUnion_fiberMult_constMult SorbInfSemiring.carrier
      (fun ν ↦ ⟨⋃ a : {p : SorbInfSemiring X // ν p ≠ 0}, a.1.carrier,
        isUpperSet_iUnion fun b ↦ b.1.upper'⟩) (fun _ ↦ rfl) μ)
  mprod_fiber μ := by
    classical
    ext u; let F (a : SorbInfSemiring X) := sorbMprod (constMult a (μ a))
    have hsum_apply (A₀ : Finset (SorbInfSemiring X)) (p : SorbInfSemiring X) :
        (∑ a ∈ A₀, constMult a (μ a)) p = if p ∈ A₀ then μ p else 0 := by
      rw [Finset.sum_apply]; simp only [constMult_def]; simp
    change u ∈ (sorbMprod μ).carrier ↔ u ∈ (sorbMprod (fiberMult F)).carrier
    rw [mem_sorbMprod_fiberMult_iff F]; refine ⟨fun hu A₀ ↦ ?_, fun hA ↦ ?_⟩
    · rw [← sorbMprod_finset_sum]; rw [mem_sorbMprod_iff] at hu ⊢; intro t
      obtain ⟨s, hs⟩ := prod_multCarrier_eq_of_le_on t fun z _ ↦ by
        rw [hsum_apply]; split_ifs; exacts [le_rfl, zero_le]
      exact hs ▸ hu s
    · rw [mem_sorbMprod_iff]; intro t
      let A₀ := t.image Sigma.fst; let ν := ∑ a ∈ A₀, constMult a (μ a)
      have huν := (mem_sorbMprod_iff ν u).mp
        ((sorbMprod_finset_sum A₀ fun a ↦ constMult a (μ a)).symm ▸ hA A₀)
      obtain ⟨s, hs⟩ := prod_multCarrier_eq_of_le_on (ν := ν) t fun z hz ↦ by
        change μ z.1 ≤ (∑ a ∈ A₀, constMult a (μ a)) z.1
        rw [hsum_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_image_of_mem Sigma.fst hz) h]
      exact hs ▸ huν s

@[simp] theorem mem_isum_sorbInfSemiring {X : Type u} [Fintype X] {ι : Type w}
    (f : ι → SorbInfSemiring X) (u : X → ℕ∞) :
    u ∈ (isum f).carrier ↔ ∃ i : ι, u ∈ (f i).carrier := by
  rw [isum_def]; exact mem_iUnion_fiberMult SorbInfSemiring.carrier f u
theorem mem_iprod_sorbInfSemiring_iff_forall_finset {X : Type u} [Fintype X] {ι : Type w}
    (f : ι → SorbInfSemiring X) (u : X → ℕ∞) :
    u ∈ (iprod f).carrier ↔ ∀ s : Finset ι, u ∈ (∏ i ∈ s, f i).carrier := by
  rw [iprod_def]; exact mem_sorbMprod_fiberMult_iff f u
theorem mem_iprod_sorbInfSemiring {X : Type u} [Fintype X] {ι : Type w}
    (f : ι → SorbInfSemiring X) (u : X → ℕ∞) : u ∈ (iprod f).carrier ↔
      ∃ m : ι → (X → ℕ∞), (∀ i : ι, m i ∈ (f i).carrier) ∧
        (fun x ↦ enatCoordSum fun i ↦ m i x) ≤ u := by
  rw [mem_iprod_sorbInfSemiring_iff_forall_finset, forall_finset_prod_iff_exists_coordSum]

end Papers.arxiv_2308_04910
